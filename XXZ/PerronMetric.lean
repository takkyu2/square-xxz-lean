module

public import XXZ.PerronBalance

/-!
# A bounded distance on the two leading rays
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Perron

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] {A B C D P Q : Matrix I I ℝ} {v w l r u : I → ℝ}
  {a b c d e h s t ε δ x y : ℝ} {i j : I} {m n : ℕ}

def discrepancy (x : ℝ) := min 1 |x|

theorem exp_floor (x : ℝ) : 1 - Real.exp x ≤ discrepancy x :=
  le_min (by linarith [Real.exp_pos x]) (by linarith [Real.add_one_le_exp x,neg_le_abs x])

theorem exp_deviation (x : ℝ) : discrepancy x ≤ 2*|1-Real.exp x| := by
  rcases le_total 0 x with hx|hx
  · exact (min_le_right _ _).trans (by
      rw [abs_of_nonneg hx]
      linarith [neg_le_abs (1-Real.exp x),Real.add_one_le_exp x])
  have hd : 0 < 1-x := by linarith
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
  have hv : discrepancy x ≤ 2*(1-Real.exp x) := by
    apply le_of_mul_le_mul_left _ hd
    rcases le_total x (-1) with h|h
    · have h₁ := mul_le_mul_of_nonneg_left (show discrepancy x ≤ 1 from min_le_left _ _) hd.le
      linarith
    have h₁ := mul_le_mul_of_nonneg_left (show discrepancy x ≤ -x from
      (min_le_right _ _).trans_eq (abs_of_nonpos hx)) hd.le
    nlinarith only [hu,h₁,h,hx]
  exact hv.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

def dist (l r : I → ℝ) (i j : I) := discrepancy (potential l r i - potential l r j)

def gap (l r : I → ℝ) (i j : I) := l i * r j + l j * r i - 2*root l r i*root l r j

omit [Fintype I] in
theorem dist_mem (l r : I → ℝ) (i j : I) : dist l r i j ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩

omit [Fintype I] in
theorem dist_tri (l r : I → ℝ) (i j k : I) :
    dist l r i k ≤ dist l r i j + dist l r j k := by
  rcases lt_or_ge |potential l r i - potential l r j| 1 with h|h
  · rcases lt_or_ge |potential l r j - potential l r k| 1 with g|g
    · refine (min_le_right _ _).trans ?_
      rw [dist,dist,discrepancy,discrepancy,min_eq_right h.le,min_eq_right g.le]
      exact abs_sub_le ..
    have hv : dist l r j k = 1 := min_eq_left g
    linarith only [(dist_mem l r i k).2,(dist_mem l r i j).1,hv]
  have hv : dist l r i j = 1 := min_eq_left h
  linarith only [(dist_mem l r i k).2,(dist_mem l r j k).1,hv]

omit [Fintype I] in
theorem dist_error (hl : Full l) (hr : Full r) (i j : I) :
    l i*r j - root l r i * root l r j ≤ l i*r j * dist l r i j := by
  have hh := mul_le_mul_of_nonneg_left (exp_floor (potential l r i - potential l r j))
    (mul_pos (hl i) (hr j)).le
  rwa [mul_sub,mul_one,ratio_exp hl hr] at hh

end XY.Square.Perron
