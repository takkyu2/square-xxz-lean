module

public import XXZ.FilmCodec
public import XXZ.Sheet.Strip.Stability

/-!
# The signed permutations used in all physical insertions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


def turnBit (a : Axis) (b : Bool) : Bool := if a = 0 then b else !b

def negative (a : Axis) (b : Bool) : Bool :=
  if a = 0 then b else if a = 1 then false else !b

def signAt (a : Axis) (b : Bool) : ℝ := if negative a b then -1 else 1

def alter (a : Axis) (i : Fin w) (c : Col w) : Col w :=
  (Function.update c.1 i (turnBit a (c.1 i)), c.2)

def trigger (a : Axis) (p : Fin n) (i : Fin w) (x : Board w n) : Board w n :=
  Function.update x p (alter a i (x p))

def hit (a : Axis) (i : Fin w) (v : Col w → Mat d) (c : Col w) : Mat d :=
  signAt a (c.1 i) • v (alter a i c)

theorem letter_as (a : Axis) (x y : Bool) :
    letter a x y = if y = turnBit a x then signAt a x else 0 := by
  fin_cases a <;> cases x <;> cases y <;> norm_num [letter,turnBit,signAt,negative]

theorem alter_alter (a : Axis) (i : Fin w) (c : Col w) : alter a i (alter a i c) = c := by
  simp [alter,turnBit,apply_ite Bool.not,Function.update_idem]
  split <;> simp

theorem physical_at (i : Fin w) (a : Axis) (x y : Col w) :
    (phys w i).op (letter a) x y = if y = alter a i x then signAt a (x.1 i) else 0 := by
  rw [phys,View.op_comp,View.op_apply,View.op_apply,letter_as]
  simp only [View.first,View.point]
  by_cases h : y = alter a i x
  · subst y
    simp [alter]
    intro j hj
    simp [hj]
  simp only [h,↓reduceIte]
  by_cases h₁ : x.2 = y.2
  · by_cases h₂ : ∀ j, j ≠ i → x.1 j = y.1 j
    · by_cases h₃ : y.1 i = turnBit a (x.1 i)
      · exfalso
        apply h
        refine Prod.ext (funext fun j => ?_) h₁.symm
        by_cases hj : j = i
        · subst j
          simpa [alter] using h₃
        simp [alter,hj,h₂ _ hj]
      simp [h₃]
    simp [h₂]
  simp [h₁]


theorem dot_at (p : Fin n) (i : Fin w) (a : Axis) (x y : Board w n) :
    dot p i a x y = if y = trigger a p i x then signAt a ((x p).1 i) else 0 := by
  rw [dot,atOne_op,View.op_apply,physical_at]
  simp only [View.point]
  by_cases h : y = trigger a p i x
  · subst y
    simp [trigger]
    intro j hj
    simp [hj]
  simp only [h,↓reduceIte]
  by_cases h₁ : ∀ j, j ≠ p → x j = y j
  case neg => simp [h₁]
  by_cases h₂ : y p = alter a i (x p)
  case neg => simp [h₂]
  exfalso
  apply h
  funext j
  by_cases hj : j = p
  · subst j
    simpa [trigger] using h₂
  simp [trigger,hj,h₁ _ hj]

def act (A : Mat X) (v : X → Mat d) (x : X) : Mat d := ∑ y, A x y • v y

omit [DecidableEq X] [Fintype d] [DecidableEq d] in
theorem act_mul (A B : Mat X) (v : X → Mat d) : act (A*B) v = act A (act B v) := by
  funext x
  simp only [act,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

omit [Fintype d] [DecidableEq d] in
theorem act_dot (p : Fin n) (i : Fin w) (a : Axis) (v : Board w n → Mat d) (x : Board w n) :
    act (dot p i a) v x = signAt a ((x p).1 i) • v (trigger a p i x) := by
  simp [act,dot_at,ite_smul]

omit [DecidableEq X] [DecidableEq d] in
theorem act_trace (v : X → Mat d) {σ : Mat d} (hs : σ.PosSemidef) (A : Mat X) :
    (Strip.density v σ * A).trace = ∑ x, ((v x)ᴴ * σ * act A v x).trace := by
  rw [trace_mul_comm]
  have h := (Strip.density_positive v hs).isHermitian
  rw [Matrix.trace]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,Matrix.mul_apply,act,Finset.mul_sum,trace_sum]
  refine sum_congr rfl fun y _ => ?_
  have he := congrArg (fun (Z : Mat X) => Z x y) h.eq
  simp only [conjTranspose_apply,star_trivial] at he
  rw [he,Matrix.mul_smul,trace_smul]
  rfl

end SquareBand.Film
