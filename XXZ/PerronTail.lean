module

public import XXZ.PerronClip

/-!
# A commutator bound on the exceptional mass after an arbitrary first permutation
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

theorem Rays.tail (hr : Rays A x l r) (ha : Metzler A) (ht : 0 ≤ t)
    (h : bondBound A p t) (hp : Function.Involutive p) (hb : 1 ≤ b)
    (hq : NN Q) (hc : NN C) (hd : Below (bracket (perm p) A) C)
    (hc' : NN D) (hd' : Below (bracket Q A) D) :
    t*(b-1) * ((l ᵥ* Q) ⬝ᵥ excess r p b) ≤ avg l r (Q*C) + avg l r (D*perm p) := by
  let v := excess r p b
  have hh := dot_incr (row_nn hq hr.left.nn) (clipped ha ht h hp hr.right.nn hr.col hb hc hd)
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  have h₁ := dot_incr hr.left.nn ((op_le hd' (excess_nn r p b)).trans
    (col_le hc' (excess_le hr.right.nn (zero_le_one.trans hb) p)))
  have he : l ⬝ᵥ bracket Q A *ᵥ v =
      (l ᵥ* Q) ⬝ᵥ A *ᵥ v - x * ((l ᵥ* Q) ⬝ᵥ v) := by
    rw [bracket,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_sub,
      dotProduct_mulVec,dotProduct_mulVec l A,hr.row,smul_dotProduct,smul_eq_mul,dotProduct_mulVec l Q]
  change l ⬝ᵥ bracket Q A *ᵥ v ≤ _ at h₁
  rw [he,mulVec_mulVec] at h₁
  rw [avg,avg,← mulVec_mulVec r Q C,dotProduct_mulVec l Q]
  unfold v at h₁
  linarith only [hh,h₁]

end XY.Square.Perron
