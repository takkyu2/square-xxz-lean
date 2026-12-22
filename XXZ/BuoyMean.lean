module

public import XXZ.BuoyMenu

/-!
# Averaging exponential bounds before restricting to a class
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks}  {P : Mark L N → Prop}

section
variable {R : X → Prop}

theorem averaged [Nonempty I] (hw : ∀ x, 0 ≤ w x)
    (F : I → X → ℝ) (G : X → ℝ)
    (hb : ∀ x, G x ≤ uniform (fun i => F i x))
    (h : ∀ i, event (fun x => w x * Real.exp (F i x)) R ≤ Z) :
    event (fun x => w x * Real.exp (G x)) R ≤ Z := by
  have hi : (0:ℝ) < Fintype.card I := by positivity
  apply le_of_mul_le_mul_right _ hi
  rw [event,Finset.sum_mul]
  have he (x : X) : (if R x then w x * Real.exp (G x) else 0)*Fintype.card I ≤
      ∑ i, if R x then w x * Real.exp (F i x) else 0 := by
    by_cases hr : R x
    · simp only [ite_eq_left hr,← Finset.mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (le_div_iff₀ hi).mp ((Real.exp_le_exp.mpr (hb x)).trans (uniform_exp _))
    simp [hr]
  refine (sum_le_sum (fun x _ => he x)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm])

end

def shrink (B z : ℕ) (a : ℝ) :=
  a / ((Fintype.card (Hue × Fin z):ℝ)*(2*(B:ℝ)^3))

theorem shrink_pos [NeZero B] [NeZero z] (ha : 0 < a) : 0 < shrink B z a := by
  have := NeZero.pos B
  unfold shrink
  positivity

end XY.Square.Buoy
