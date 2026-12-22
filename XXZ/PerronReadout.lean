module

public import XXZ.PerronLoss

/-!
# Transporting nonnegative tests under a tilted transition measure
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
variable [DecidableEq I]
variable {p q : Equiv.Perm I}

def readout (l r : I → ℝ) (p : Equiv.Perm I) (v : I → ℝ) :=
  ∑ i, l i * r (p i) * v i

def test (v : I → ℝ) := ∀ i, v i ∈ Set.Icc 0 1

def charge (l r : I → ℝ) (p : Equiv.Perm I) :=
  readout l r p (fun i => dist l r i (p i))

omit [DecidableEq I] in
theorem read_le (hl : Full l) (hr : Full r) (p : Equiv.Perm I) (hv : v ≤ w) :
    readout l r p v ≤ readout l r p w := sum_le_sum fun i _ =>
  mul_le_mul_of_nonneg_left (hv i) (mul_pos (hl i) (hr _)).le

omit [DecidableEq I] in
theorem read_pos (hl : Full l) (hr : Full r) (p : Equiv.Perm I) (hv : 0 ≤ v) :
    0 ≤ readout l r p v := sum_nonneg fun i _ => mul_nonneg (mul_pos (hl i) (hr _)).le (hv i)

omit [DecidableEq I] in
theorem charge_split (hl : Full l) (hr : Full r) (p q : Equiv.Perm I) :
    charge l r (p.trans q) ≤
      readout l r (p.trans q) (fun i => dist l r i (p i)) +
      readout r l (q.symm.trans p.symm) (fun i => dist l r (q.symm i) i) := by
  unfold charge readout
  rw [← Equiv.sum_comp (p.trans q)
    (fun i => r i * l ((q.symm.trans p.symm) i) * dist l r (q.symm i) i),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [mul_comm (r _),← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_tri ..) (mul_pos (hl _) (hr _)).le

omit [DecidableEq I] in
theorem read_reverse (l r : I → ℝ) (q : Equiv.Perm I) :
    readout r l q.symm (fun i => dist l r (q.symm i) i) = charge l r q := by
  unfold charge readout
  rw [← Equiv.sum_comp q]
  simp [mul_comm]

theorem read_step (hl : Full l) (p q : Equiv.Perm I) (hv : test v) (b : ℝ) :
    readout l r (q.trans p) v ≤ b * readout l r q v + (l ᵥ* perm q) ⬝ᵥ excess r p b := by
  rw [perm_row,dotProduct,← Equiv.sum_comp q
    (fun i => (l ∘ q.symm) i * excess r p b i),readout,readout,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Equiv.trans_apply]
  have he : r (p (q i)) - b*r (q i) ≤ excess r p b (q i) := le_max_left _ _
  have ht := (mul_le_mul_of_nonneg_right he (hv i).1).trans
    (mul_le_of_le_one_right (excess_nn r p b _) (hv i).2)
  linarith only [mul_le_mul_of_nonneg_left ht (hl i).le]

theorem charge_sq (hl : Full l) (hr : Full r) (p : Equiv.Perm I) :
    charge l r p ^ 2 ≤ avg l r (perm p) * (4 * ∑ i, gap l r i (p i)) := by
  let w := fun i => l i * r (p i)
  have hw (i) : 0 ≤ w i := (mul_pos (hl i) (hr _)).le
  have he : avg l r (perm p) = ∑ i, w i := by rw [avg,perm_col]; rfl
  rw [he]
  let f i := dist l r i (p i)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i)) (fun i => √(w i) * f i)
  simp only [← mul_assoc,Real.mul_self_sqrt (hw _),mul_pow,Real.sq_sqrt (hw _)] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => hw _))
  rw [mul_sum]
  exact sum_le_sum fun i _ => dist_cost hl hr i (p i)

end XY.Square.Perron
