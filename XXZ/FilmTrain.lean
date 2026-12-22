module

public import XXZ.Sheet.Strip.Limit

/-!
# Exactly alternating virtual densities along a finite chain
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


def shift (b : Bool) (n : ℕ) : Bool := if n%2 = 0 then b else !b

@[simp] theorem shift_zero (b : Bool) : shift b 0 = b := rfl
@[simp] theorem shift_one (b : Bool) : shift b 1 = !b := rfl

theorem shift_add (b : Bool) (n m : ℕ) : shift b (n+m) = shift (shift b n) m := by
  unfold shift
  cases b <;> split_ifs <;> first | rfl | omega

def train (T : Bool → k → f → Mat d) (b : Bool) (n : ℕ)
    (q : Fin n → k) (x : Fin n → f) :=
  (List.ofFn fun i => T (shift b i) (q i) (x i)).prod

def scheme (t : Bool → f → Mat d) (b : Bool) (n : ℕ) (x : Fin n → f) :=
  (List.ofFn fun i => t (shift b i) (x i)).prod

omit [Fintype k] [Fintype f] in
theorem train_add (T : Bool → k → f → Mat d) (b : Bool) (n m : ℕ)
    (u : Fin (n+m) → k) (x : Fin (n+m) → f) :
    train T b (n+m) u x = thenCols (train T b n) (train T (shift b n) m)
      ((Fin.appendEquiv n m).symm u) ((Fin.appendEquiv n m).symm x) := by
  rw [train,List.ofFn_add,List.prod_append]
  simp only [Fin.val_natAdd,shift_add]
  rfl

omit [Fintype k] [Fintype f] in
theorem train_one (T : Bool → k → f → Mat d) (b : Bool) (q : Fin 1 → k) (x : Fin 1 → f) :
    train T b 1 q x = T b (singleton k q) (singleton f x) := by
  rw [train,List.ofFn_succ]
  simp
  rfl

theorem train_protected (h : ∀ b, Protected (T b) (ρ b) (ρ (!b)) q a) (b : Bool) (n : ℕ) :
    Protected (train T b n) (ρ b) (ρ (shift b n)) (fun _ => q) (a^n) := by
  induction n with
  | zero =>
    refine ⟨⟨?_,?_⟩,?_,by simp⟩ <;> simp [train,gram,push]
    exact nonneg_iff_posSemidef.mp le_rfl
  | succ n ih =>
    have h₁ : Protected (train T (shift b n) 1) (ρ (shift b n))
        (ρ (!(shift b n))) (fun _ => q) a :=
      (h _).rename (singleton _) (singleton _) (train_one T _) _ rfl
    rw [pow_succ,shift_add,shift_one]
    exact (ih.thenCols h₁).rename (Fin.appendEquiv n 1).symm
      (Fin.appendEquiv n 1).symm (train_add T b n 1) _ rfl

omit [Fintype k] [Fintype f] in
theorem train_mark {t : Bool → f → Mat d} (hm : ∀ b x, T b q x = s • t b x)
    (n : ℕ) (b : Bool) (x : Fin n → f) :
    train T b n (fun _ => q) x = s^n • scheme t b n x := by
  induction n generalizing b with
  | zero => simp [train,scheme]
  | succ n ih =>
    rw [train,scheme,List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    simp only [Fin.val_zero,shift_zero,Fin.val_succ,show ∀ i, shift b (i+1) = shift (!b) i
      from fun i => by rw [Nat.add_comm,shift_add,shift_one]]
    change T b q (x 0) * train T (!b) n (fun _ => q) (fun i => x i.succ) =
      s^(n+1) • (t b (x 0) * scheme t (!b) n (fun i => x i.succ))
    rw [hm,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']

end SquareBand.Strip
