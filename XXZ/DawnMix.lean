module

public import XXZ.DawnFlicker

/-!
# Allocating summable convex weights to the dyadic levels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

theorem mix (hw : ∀ x, 0 ≤ w x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hf : Cost w Z c f) (hg : Cost w Z c g) :
    Cost w Z c (fun x => a*f x+b*g x) := by
  have hp (x : X) : w x * Real.exp (a*f x+b*g x) ≤
      a*(w x * Real.exp (f x))+b*(w x * Real.exp (g x)) := by
    have hh := convexOn_exp.2 (Set.mem_univ (f x)) (Set.mem_univ (g x)) ha hb he
    refine (mul_le_mul_of_nonneg_left hh (hw x)).trans ?_
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  refine (sum_le_sum (fun x _ => hp x)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hg hb)).trans ?_
  rw [← add_mul,he,one_mul]

def slope (a y : ℝ) := a*y/(2*y-1)

theorem slope_lower (ha : 0 ≤ a) (hy : 1 ≤ y) : a/2 ≤ slope a y := by
  rw [slope,le_div_iff₀ (by linarith)]
  linarith

theorem double (hw : ∀ x, 0 ≤ w x) (hy : 1 ≤ y)
    (hf : Cost w Z c (fun x => slope a y*f x))
    (hg : Cost w Z c (fun x => (a*(2*y)^2)*g x)) :
    Cost w Z c (fun x => slope a (2*y)*(f x+2*y*g x)) := by
  have hp : 0 < 4*y-1 := by linarith
  have hq : 0 < 2*y-1 := by linarith
  have h := mix hw (show 0 ≤ (2*(2*y-1))/(4*y-1) by positivity)
    (show 0 ≤ 1/(4*y-1) by positivity) (by rw [← add_div,div_eq_iff hp.ne']; ring) hf hg
  refine h.le hw fun x => le_of_eq ?_
  rw [slope,slope,show 2*(2*y)-1=4*y-1 by ring]
  field_simp

end XY.Square.Dawn
