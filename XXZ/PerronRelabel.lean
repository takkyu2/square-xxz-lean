module

public import XXZ.PerronLimit

/-!
# Positive permutation actions on occupation vectors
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

def perm (p : Equiv.Perm I) : Matrix I I ℝ :=
  Matrix.of fun i j => if p i = j then 1 else 0

omit [Fintype I] in
theorem perm_nn (p : Equiv.Perm I) : NN (perm p) := by
  intro i j
  simp only [perm,Matrix.of_apply]
  split <;> norm_num

theorem perm_col (p : Equiv.Perm I) (v : I → ℝ) : perm p *ᵥ v = v ∘ p := by
  funext i
  simp [perm,mulVec,dotProduct]

theorem perm_row (p : Equiv.Perm I) (v : I → ℝ) : v ᵥ* perm p = v ∘ p.symm := by
  funext i
  simp [perm,vecMul,dotProduct,← Equiv.eq_symm_apply]

omit [Fintype I] in
theorem perm_id : perm (Equiv.refl I) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [perm,Matrix.one_apply,h]

theorem perm_trans (p q : Equiv.Perm I) : perm (p.trans q) = perm p * perm q := by
  ext i j
  simp only [perm,Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  by_cases h : q (p i) = j <;> simp [h]

def bondBound (A : Matrix I I ℝ) (p : Equiv.Perm I) (t : ℝ) :=
  ∀ i, i ≠ p i → t ≤ A i (p i)

end XY.Square.Perron
