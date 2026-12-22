module

public import Mathlib

/-!
# Two antiderivatives for a finite sine transform
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Real

variable {X : Type} [Fintype X] {c p e : X → ℝ} {N a u z v d : ℝ}

theorem along {f g : ℝ → ℝ} (hu : u ≤ z) (hf : ∀ r ∈ Set.Icc u z, HasDerivAt f (g r) r)
    (hg : ∀ r ∈ Set.Icc u z, |g r| ≤ a) :
    |f z - f u| ≤ a * (z-u) := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hf r hr).hasDerivWithinAt)
    (fun r hr => show ‖g r‖ ≤ a by rw [Real.norm_eq_abs]; exact hg r hr)
    (convex_Icc u z) (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)] at hh

def tail (a u r : ℝ) :=
  exp (-a*r) * (a*sin (r*u) + u*cos (r*u)) / (a^2+u^2)

theorem dtail (ha : 0 < a) (u r : ℝ) :
    HasDerivAt (tail a u) (-exp (-a*r) * sin (r*u)) r := by
  have ht := (hasDerivAt_id' r).mul_const u
  have hh := ((((hasDerivAt_id' r).const_mul (-a)).exp.mul
    ((ht.sin.const_mul a).add (ht.cos.const_mul u))).div_const (a^2+u^2))
  convert hh using 1 <;> try rfl
  simp only [Pi.add_apply]
  have hd : 0 < a^2+u^2 := by positivity
  field_simp
  ring

theorem tail_bound (ha : 0 < a) (hu : 0 ≤ u) (r : ℝ) :
    |tail a u r| ≤ exp (-a*r) * (2/a) := by
  rw [tail,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by positivity : 0 < a^2+u^2),
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_div_iff₀ (by positivity) ha]
  have hh : |a*sin (r*u) + u*cos (r*u)| ≤ a + u := by
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_sin_le_one _)
    · rw [abs_mul,abs_of_nonneg hu]
      exact mul_le_of_le_one_right hu (abs_cos_le_one _)
  nlinarith [mul_le_mul_of_nonneg_right hh ha.le,sq_nonneg (a-u)]

def angle (u a : ℝ) := π/2-arctan (u/a)

theorem dangle (ha : 0 < a) (u : ℝ) :
    HasDerivAt (angle u) (u/(a^2+u^2)) a := by
  have ht := (((hasDerivAt_const a u).div (hasDerivAt_id' a) ha.ne').arctan).const_sub (π/2)
  convert ht using 1 <;> try rfl
  simp only [Pi.div_apply]
  have hd : 0 < a^2+u^2 := by positivity
  field_simp
  ring

theorem low_angle (hN : 0 < N) (hu : 0 ≤ u) :
    |angle u (1/N^2)| ≤ 1/N + 6 * exp (-N*u) := by
  unfold angle
  rw [abs_of_pos (sub_pos.mpr (arctan_lt_pi_div_two _))]
  by_cases h : N*u ≤ 1
  · have hp : 1/3 ≤ exp (-N*u) := by
      rw [neg_mul,exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [exp_le_exp.mpr h,exp_one_lt_d9]
    have ha := arctan_nonneg.mpr (show 0 ≤ u/(1/N^2) by positivity)
    linarith only [hp,ha,pi_lt_four,show 0 < 1/N by positivity]
  have hu' : 0 < u := lt_of_le_of_ne hu (by rintro rfl; simp at h)
  rw [← arctan_inv_of_pos (by positivity : 0 < u/(1/N^2))]
  refine (arctan_le_self (by positivity)).trans ((le_add_of_nonneg_right
    (by positivity : 0 ≤ 6 * exp (-N*u))).trans' ?_)
  field_simp
  nlinarith

end XY.Square.Near
