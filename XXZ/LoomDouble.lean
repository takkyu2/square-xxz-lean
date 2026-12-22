module

public import XXZ.LoomContext

/-!
# The directed pair and its price on a horizontal seam
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)

variable {A : Type} {l r : Wing ℤ} {b k} {f g : A → α}


def flip : Moves Bool where
  edges := {(true,false)}
  left := by simp [Set.InjOn]
  right := by simp [Set.InjOn]

omit [Fintype α] in
theorem same_show {n : ℕ} {x y : Rail α n} (h : rowAt b k x = rowAt b k y) :
    showRow b x k = showRow b y k := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => rw [show_at,show_at]; exact congrFun h j

omit [Fintype α] in
theorem Lower.localH (h : Lower b k f g) (c : Context A b k l r) :
    Frame.Local b (centerH (l:=l) (r:=r) (b:=b) (k:=k) f g)
      (centerH f g (c,true)) id k (hop k) flip := by
  constructor
  · intro e he
    simp [flip] at he
    simp [he]
  · intro d i
    have hs := same_show ((h.source d).trans (h.source c).symm)
    cases i
    · simp [h.change d,hs]
    exact hs
  intro d e he
  simp [flip] at he
  rw [he]
  exact h.change d

omit [Fintype α] in
theorem horizontal_bit (k : ℕ) (l r : Wing ℤ) (i : Fin 8) :
    rowH l r 1 0 i + hop k k i.castSucc = rowH l r 0 1 i := by
  fin_cases i <;> simp [rowH,hop,mark,right,XY.Square.Weld.dot,Fin.castSucc]

variable [Fintype A]

def movement {b : α → ℕ → ℤ} {k : ℕ} (f g : A → α) (l r : Wing ℤ) :=
  ∑ i, ∑ j, joint p (curtain p b k l (g i) (f i)) (curtain p b k r (g j) (f j))
    (f i) (g j) (g i) (f j)

theorem local_nonneg {n : ℕ} {α' J : Type} [Fintype α'] [Fintype J] [DecidableEq J]
    (h : p.Ready) (a : α' × J → Rail α n) (ha : Keeps a) :
    (p.localSum a).PosSemidef := by
  rw [← p.read_sum h ha,sumInside]
  let F := Bundle.normal (I:=I) ∘ a
  have he : (Matrix.of fun i j => ∑ c, (p.repaired h).mix n (F (c,i)) (F (c,j))) =
      ∑ c, ((p.repaired h).mix n).submatrix (fun i => F (c,i)) (fun i => F (c,i)) := by
    ext i j
    simp [Matrix.sum_apply]
  rw [he]
  exact nonneg_iff_posSemidef.mp (sum_nonneg fun i _ =>
    (((p.repaired h).mix_psd n).submatrix (fun j => F (i,j))).nonneg)

set_option maxHeartbeats 600000 in
theorem payment (l r : Wing ℤ) (h : p.Ready) :
    trace (p.localSum (centerH (l:=l) (r:=r) (b:=b) (k:=k) f g) * flip.op) =
    movement p (b:=b) (k:=k) f g l r := by
  let a := centerH (l:=l) (r:=r) (b:=b) (k:=k) f g
  have hp := local_nonneg p h a (by intro c i j; exact ⟨rfl,rfl⟩)
  rw [flip.price hp]
  change (∑ e ∈ ({(true,false)} : Finset (Bool × Bool)), p.localSum a e.1 e.2) = _
  rw [sum_singleton,Bundle.localSum,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,movement]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [a,centerH,Bool.false_eq_true,↓reduceIte,localH,curtain]
  exact joint_sum p _ _ _ _ _ _

end XY.Square.Weld.Loom
