module

public import XXZ.FilmTrain

/-!
# Stationary windows and the cost of discarded outcomes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Strip

open Finset Matrix
open scoped MatrixOrder Kronecker

variable {d f k : Type} [Fintype d] [DecidableEq d] [Fintype f] [Fintype k]
  {T : Bool → k → f → Mat d} {ρ : Bool → Mat d} {a s : ℝ} {q : k} {L n : ℕ}


def window (T : Bool → k → f → Mat d) (b : Bool) (i : Bath.Starts L n) :=
  thenCols (thenCols (train T b i.val) (train T (shift b i.val) n))
    (train T (shift b (i.val+n)) (L-(i.val+n)))

omit [Fintype k] [Fintype f] in
theorem train_order (T : Bool → k → f → Mat d) (b : Bool) (i : Bath.Starts L n)
    (q : Fin L → k) (x : Fin L → f) :
    train T b L q x = window T b i (ordered k i q) (ordered f i x) := by
  have he : L = i.val + n + (L-(i.val+n)) := by
    have := Bath.fits (L := L) (k := n) i
    omega
  rw [train,List.ofFn_congr he,List.ofFn_add,List.prod_append,
    List.ofFn_add,List.prod_append]
  have hv {n m : ℕ} (i : Fin n) (h : n ≤ m) : (Fin.castLE h i).val = i.val := rfl
  simp only [Fin.val_cast,hv,Fin.val_natAdd,shift_add]
  unfold window
  rw [shift_add]
  rfl

structure March (T : Bool → k → f → Mat d) (ρ : Bool → Mat d) (q : k) (a : ℝ) : Prop where
  flow : ∀ b, Protected (T b) (ρ b) (ρ (!b)) q a
  pos : ∀ b, (ρ b).PosSemidef
  norm : ∀ b, (ρ b).trace = 1

def block (T : Bool → k → f → Mat d) (ρ : Bool → Mat d) (b : Bool) (n : ℕ) :=
  state (train T b n) (ρ b)

namespace March

theorem normal (h : March T ρ q a) (b : Bool) (n : ℕ) :
    (block T ρ b n).trace = 1 :=
  (train_protected h.flow b n).toFlow.state_trace.trans (h.norm _)

theorem positive (h : March T ρ q a) (b : Bool) (n : ℕ) :
    (block T ρ b n).PosSemidef := state_positive _ (h.pos b)

set_option maxHeartbeats 600000 in
theorem restrict (h : March T ρ q a) (b : Bool) (i : Bath.Starts L n) (x y : Fin n → f) :
    ∑ z, (Matrix.reindex (Bath.segment f i) (Bath.segment f i)
      (block T ρ b L)) (x,z) (y,z) = block T ρ (shift b i.val) n x y := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ ((train_protected h.flow b i.val).toFlow.erase_left
    (train T (shift b i.val) n) x y)
  refine sum_congr rfl fun l _ => ?_
  refine Eq.trans ?_ ((train_protected h.flow (shift b (i.val+n)) (L-(i.val+n))).toFlow.erase_right
    (thenCols (train T b i.val) (train T (shift b i.val) n)) (ρ b) (l,x) (l,y))
  refine sum_congr rfl fun a _ => ?_
  rw [block,Matrix.reindex_apply,Matrix.submatrix_apply,
    state_rename (ordered k i) (ordered f i) (train_order T b i)]
  simp [ordered,window]

theorem local_trace [DecidableEq f] (h : March T ρ q a) (b : Bool) (i : Bath.Starts L n)
    (A : Mat (Fin n → f)) :
    (block T ρ b L * Bath.lift i A).trace =
      (block T ρ (shift b i.val) n * A).trace := by
  rw [trace_rename _ _ (Bath.split f i).symm,Equiv.symm_symm,Bath.lift_eq]
  exact restrict_left _ _ _ (h.restrict b i)

theorem trial (h : March T ρ q a) {t : Bool → f → Mat d}
    (hm : ∀ b x, T b q x = s • t b x) (b : Bool)
    {A : Mat (Fin n → f)} {c : ℝ} (hc : 0 ≤ c) (ha : Bath.Rayleigh (-A) (-c)) :
    (block T ρ b n * A).trace ≤
      (s^n)^2 * (density (scheme t b n) (ρ b) * A).trace + c * (1 - a^n) :=
  (train_protected h.flow b n).upper (h.pos b) (h.norm b) (h.norm _) hc ha (train_mark hm n b)

end March

end SquareBand.Strip
