module

public import XXZ.FacetBoost

/-!
# Passing small probabilities through a conditional resampling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I J : Type} [Fintype X] {Z s r q : ℝ} {w : X → ℝ} {E : I → X → Prop}

variable {D : Type} [Fintype D]

def uniform (f : D → ℝ) := (∑ d, f d) / Fintype.card D

theorem uniform_exp [Nonempty D] (f : D → ℝ) :
    Real.exp (uniform f) ≤ uniform (fun d => Real.exp (f d)) := by
  have hc : 0 < (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  have he := convexOn_exp.map_sum_le (t:=univ) (w:=fun _ : D => (Fintype.card D:ℝ)⁻¹)
    (p:=f) (fun _ _ => by positivity) (by simp [hc.ne']) (fun _ _ => Set.mem_univ _)
  simpa only [uniform,div_eq_inv_mul,smul_eq_mul,← Finset.mul_sum] using he

omit [Fintype X] in
theorem uniform_num (A : Finset I) (E : I → X → Prop) (g : D → X) (s : ℝ) :
    uniform (fun d => s * num A E (g d)) = s * ∑ i ∈ A, share (fun d => E i (g d)) := by
  simp only [uniform,num,share,← Finset.mul_sum,mul_div_assoc,← Finset.sum_div]
  rw [sum_comm]

theorem Rare.condition {Y : Type} [Fintype Y] {μ : Y → ℝ}
    {B : Y → Type} [∀ y, Fintype (B y)] [∀ y, Nonempty (B y)]
    (he : Rare w Z s E) (hz : 0 ≤ Z) (hs : 0 ≤ s) (hw : ∀ y, 0 ≤ μ y)
    (g : ∀ y, B y → X)
    (heq : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
      ∑ y, μ y * uniform (fun d => f (g y d)) ≤ ∑ x, w x * f x)
    (r : ℝ) :
    Rare μ Z (s*r - Real.log 2) (fun i y => r ≤ share (fun d => E i (g y d))) := by
  intro A
  let f (y : Y) := uniform (fun d => s * num A E (g y d))
  have h : ∑ y, μ y * Real.exp (f y) ≤ Z * 2^A.card := by
    refine le_trans ?_ ((heq (fun x => Real.exp (s * num A E x))
      (fun _ => (Real.exp_pos _).le)).trans (he.exponential hz hs A))
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (uniform_exp _) (hw y)
  refine (event_test (r:=s*(A.card*r)) hw _ f ?_).trans
    ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_)
  · intro y hy
    rw [show f y = _ from uniform_num A E (g y) s]
    apply mul_le_mul_of_nonneg_left _ hs
    simpa using sum_le_sum (s:=A) (f:=fun _ => r)
      (g:=fun i => share (fun d => E i (g y d))) hy
  rw [show (2:ℝ)^A.card = Real.exp (A.card * Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],mul_assoc,← Real.exp_add]
  apply le_of_eq
  congr 2
  ring

end XY.Square.Facet
