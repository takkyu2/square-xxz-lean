module

public import XXZ.PerronLimit

/-!
# The product of the two leading eigenvectors gives a balanced diagonal law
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

def root (l r : I → ℝ) (i : I) : ℝ := √(l i * r i)

omit [Fintype I] in
theorem root_sq (hl : Full l) (hr : Full r) (i : I) : root l r i ^ 2 = l i * r i :=
  Real.sq_sqrt (mul_pos (hl i) (hr i)).le

omit [Fintype I] in
theorem root_full (hl : Full l) (hr : Full r) : Full (root l r) :=
  fun i => Real.sqrt_pos.mpr (mul_pos (hl i) (hr i))

theorem Rays.root_unit (h : Rays A x l r) : root l r ⬝ᵥ root l r = 1 := by
  rw [← h.unit]
  exact sum_congr rfl fun i _ => (sq _).symm.trans (root_sq h.left h.right _)

theorem avg_sum (l r : I → ℝ) (A : Matrix I I ℝ) :
    avg l r A = ∑ i, ∑ j, l i * r j * A i j := by
  simp only [avg,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Rays.balance (h : Rays A x l r) (f : I → ℝ) :
    (∑ i, ∑ j, l i*r j*A i j*(f i - f j)) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  have he : (∑ i, ∑ j, l i*r j*A i j*f i) = avg (l*f) r A := by
    rw [avg_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  have hf : (∑ i, ∑ j, l i*r j*A i j*f j) = avg l (r*f) A := by
    rw [avg_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  rw [he,hf,avg,avg,h.col,dotProduct_mulVec l A,h.row,dotProduct_smul,smul_dotProduct,sub_eq_zero]
  congr 1
  exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring

def potential (l r : I → ℝ) (i : I) := Real.log (r i / root l r i)

omit [Fintype I] in
theorem ratio_exp (hl : Full l) (hr : Full r) (i j : I) :
    l i * r j * Real.exp (potential l r i - potential l r j) = root l r i * root l r j := by
  have hv := root_full hl hr
  rw [potential,potential,Real.exp_sub,Real.exp_log (div_pos (hr i) (hv i)),
    Real.exp_log (div_pos (hr j) (hv j))]
  have hi := hv i
  have hj := hv j
  have hk := hr j
  field_simp
  nlinarith only [root_sq hl hr i]

theorem Rays.upper (h : Rays A x l r) (ha : Metzler A) : x ≤ avg (root l r) (root l r) A := by
  let f := potential l r
  have he : avg l r A + (∑ i, ∑ j, l i*r j*A i j*(f i - f j)) = x := by
    rw [h.balance,h.value,add_zero]
  rw [← he,avg_sum,avg_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hh : i = j
  · subst j; rw [sub_self,mul_zero,add_zero,← sq,root_sq h.left h.right]
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f i-f j))
    (mul_pos (h.left i) (h.right j)).le
  rw [ratio_exp h.left h.right] at hv
  linarith only [mul_le_mul_of_nonneg_right hv (ha i j hh)]

end XY.Square.Perron
