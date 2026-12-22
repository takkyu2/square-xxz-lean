module

public import XXZ.PerronMetric
public import XXZ.PerronTail

/-!
# Per-edge dissipation from the difference of the two quadratic forms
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

omit [Fintype I] in
theorem gap_formula (hl : Full l) (hr : Full r) (i j : I) :
    gap l r i j = l i*r j * (1-Real.exp (potential l r i - potential l r j))^2 := by
  let z := potential l r i - potential l r j
  have hu := ratio_exp hl hr i j
  have hh : l i * r j * Real.exp z ^ 2 = l j * r i := by
    have he := ratio_exp hl hr j i
    rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne',
      mul_comm (root l r j),← hu] at he
    exact (by unfold z; linarith only [he])
  unfold gap
  unfold z at hh
  linarith only [hh,hu]

omit [Fintype I] in
theorem gap_nn (hl : Full l) (hr : Full r) (i j : I) : 0 ≤ gap l r i j := by
  rw [gap_formula hl hr]
  exact mul_nonneg (mul_pos (hl i) (hr j)).le (sq_nonneg _)

omit [Fintype I] in
theorem gap_diag (hl : Full l) (hr : Full r) (i : I) : gap l r i i = 0 := by
  simp [gap_formula hl hr]

omit [Fintype I] in
theorem dist_cost (hl : Full l) (hr : Full r) (i j : I) :
    l i*r j * dist l r i j ^ 2 ≤ 4 * gap l r i j := by
  have hv := pow_le_pow_left₀ (dist_mem l r i j).1
    (exp_deviation (potential l r i - potential l r j)) 2
  rw [mul_pow,sq_abs] at hv
  rw [gap_formula hl hr,mul_left_comm (4:ℝ),show (4:ℝ) = 2^2 by norm_num]
  exact mul_le_mul_of_nonneg_left hv (mul_pos (hl i) (hr j)).le

theorem cost_sum (l r : I → ℝ) (ha : A.IsSymm) :
    (∑ i, ∑ j, gap l r i j * A i j) =
      2 * (avg l r A - avg (root l r) (root l r) A) := by
  have hh : (∑ i, ∑ j, l j * r i * A i j) = avg l r A := by
    rw [sum_comm,avg_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ha.apply i j]
  rw [avg_sum (root l r)]
  simp only [gap,sub_mul,add_mul,mul_assoc (2:ℝ),sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [hh,avg_sum]
  ring

theorem loss (hl : Full l) (hr : Full r) (ha : A.IsSymm) (hm : Metzler A)
    {p : Equiv.Perm I} (h : bondBound A p t) :
    t * ∑ i, gap l r i (p i) ≤
      2 * (avg l r A - avg (root l r) (root l r) A) := by
  rw [← cost_sum l r ha,mul_sum]
  have hg (i j) : 0 ≤ gap l r i j * A i j := by
    by_cases he : i = j
    · simp [he,gap_diag hl hr]
    exact mul_nonneg (gap_nn hl hr _ _) (hm i j he)
  refine sum_le_sum fun i _ => le_trans ?_ (single_le_sum (f:=fun j => gap l r i j * A i j)
    (fun j _ => hg i j) (mem_univ (p i)))
  by_cases he : i = p i
  · rw [← he,gap_diag hl hr,mul_zero,zero_mul]
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left (h i he) (gap_nn hl hr _ _)

end XY.Square.Perron
