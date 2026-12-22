module

public import XXZ.FrostConcentration

/-!
# Uniform mixtures of exponential tests with the same reference mass
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

def Cost (w : X → ℝ) (Z a : ℝ) (f : X → ℝ) :=
  (∑ x, w x * Real.exp (f x)) ≤ Z * Real.exp a

theorem Cost.le (h : Cost w Z a f) (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, g x ≤ f x) :
    Cost w Z a g :=
  le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hg x)) (hw x)) h

theorem Cost.raise (h : Cost w Z a f) (hz : 0 ≤ Z) (hc : a ≤ c) :
    Cost w Z c f :=
  le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) hz)

theorem Cost.tail (h : Cost w Z a f) (hw : ∀ x, 0 ≤ w x)
    (p : X → Prop) (hp : ∀ x, p x → s ≤ f x) :
    event w p ≤ Z * Real.exp (a-s) := by
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc]
  exact (event_test hw p f hp).trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

theorem blend [Nonempty I] (hw : ∀ x, 0 ≤ w x)
    {F : I → X → ℝ} (h : ∀ i, Cost w Z a (F i)) :
    Cost w Z a (fun x => uniform (fun i => F i x)) := by
  have hb : ∀ x, w x * Real.exp (uniform (fun i => F i x)) ≤
      w x * uniform (fun i => Real.exp (F i x)) :=
    fun x => mul_le_mul_of_nonneg_left (uniform_exp _) (hw x)
  refine (sum_le_sum (fun x _ => hb x)).trans ?_
  have hc := uniform_le (f:=fun i => ∑ x, w x * Real.exp (F i x))
    (g:=fun _ => Z * Real.exp a) h
  rw [uniform_const] at hc
  simp only [uniform,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div] at hc ⊢
  rw [sum_comm]
  exact hc

theorem mixture [Nonempty I] (hw : ∀ x, 0 ≤ w x)
    {F : I → X → ℝ} (h : ∀ i, Cost w Z a (fun x => y * F i x))
    (hy : 0 ≤ y) (hg : ∀ x, g x ≤ uniform (fun i => F i x)) :
    Cost w Z a (fun x => y * g x) := by
  apply (blend hw h).le hw
  intro x
  rw [uniform_scale]
  exact mul_le_mul_of_nonneg_left (hg x) hy

end XY.Square.Sleet
