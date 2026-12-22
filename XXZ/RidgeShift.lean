module

public import XXZ.RidgeLimit

/-!
# Converting between conditional bounds and weighted tails
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {P Q : X → Prop} {b : ℝ}

theorem plain (hp : event w P ≤ Z * Real.exp (-a)) :
    Limit w Z P (fun _ => a) := by
  have he := mul_le_mul_of_nonneg_right hp (Real.exp_pos a).le
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at he
  simpa only [limit_iff,event,Finset.sum_mul,ite_mul,zero_mul] using he

theorem off (hw : ∀ x, 0 ≤ w x) (hc : Cost w Z c f) (P : X → Prop) :
    Limit w Z P (fun x => f x - c) := by
  apply shift.mpr
  refine (sum_le_sum ?_).trans hc
  intro x _
  split
  · exact le_rfl
  exact mul_nonneg (hw x) (Real.exp_pos _).le

theorem Limit.to_bound (hf : Limit w Z P f)
    (h : ∀ x, P x → g x ≤ w x * Real.exp (f x+a)) :
    event g P ≤ Z * Real.exp a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf.bound (Real.exp_pos _).le)
  rw [event,event,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hp
    rw [mul_assoc,← Real.exp_add]
    exact h x hp
  simp

theorem Limit.tail (hf : Limit w Z P f) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ x, Q x → P x) (hh : ∀ x, Q x → a ≤ f x) :
    event w Q ≤ Z * Real.exp (-a) := by
  refine (hf.le hw hp hh).to_bound ?_
  intro x _
  simp

end XY.Square.Ridge
