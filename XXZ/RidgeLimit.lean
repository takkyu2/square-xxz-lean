module

public import XXZ.RidgeCorner

/-!
# Conditional exponential bounds normalized to the full trace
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

variable {P Q : X → Prop}

def restrict (w : X → ℝ) (P : X → Prop) (x : X) := if P x then w x else 0

def Limit (w : X → ℝ) (Z : ℝ) (P : X → Prop) (f : X → ℝ) := Cost (restrict w P) Z 0 f

theorem Limit.bound (hf : Limit w Z P f) :
    event (fun x => w x * Real.exp (f x)) P ≤ Z := by
  simpa only [Limit,Cost,restrict,event,ite_mul,zero_mul,Real.exp_zero,mul_one] using hf

theorem limit_iff :
    Limit w Z P f ↔ event (fun x => w x * Real.exp (f x)) P ≤ Z := by
  simp only [Limit,Cost,restrict,event,ite_mul,zero_mul,Real.exp_zero,mul_one]

theorem Limit.le (hf : Limit w Z P f) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, Q x → P x)
    (hg : ∀ x, Q x → g x ≤ f x) : Limit w Z Q g := by
  apply limit_iff.mpr
  refine le_trans (sum_le_sum ?_) hf.bound
  intro x _
  by_cases h : Q x
  · simp only [h,hp x h,ite_true]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hg x h)) (hw x)
  simp only [h,ite_false]
  split
  · exact mul_nonneg (hw x) (Real.exp_pos _).le
  exact le_rfl

theorem Limit.mix (hf : Limit w Z P f) (hg : Limit w Z P g) (hw : ∀ x, 0 ≤ w x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    Limit w Z P (fun x => a*f x+b*g x) := by
  apply Dawn.mix _ ha hb he hf hg
  intro x
  unfold restrict
  split <;> simp [hw]

theorem shift {P : X → Prop} :
    Limit w Z P (fun x => f x-a) ↔
      event (fun x => w x * Real.exp (f x)) P ≤ Z*Real.exp a := by
  rw [limit_iff,← div_le_iff₀ (Real.exp_pos _)]
  simp only [event,Real.exp_sub,mul_div_assoc,Finset.sum_div,ite_div,zero_div]

end XY.Square.Ridge
