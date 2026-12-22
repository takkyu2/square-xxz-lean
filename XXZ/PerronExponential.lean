module

public import XXZ.PerronDecay

/-!
# A generator and its transfer matrix share the same left and right rays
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

def avg (l r : I → ℝ) (A : Matrix I I ℝ) := l ⬝ᵥ A *ᵥ r

theorem Rays.transfer (h : Rays A x l r) (ha : Positive A) (hx : 0 < x)
    (hb : Commute B A) : Rays B (avg l r B) l r := by
  have hc := (h.commute ha hx hb).eq
  have hv := congrArg (fun M => M *ᵥ r) hc
  have hw := congrArg (fun M => l ᵥ* M) hc
  refine ⟨h.left,h.right,h.unit,?_,?_⟩
  · simp only [← mulVec_mulVec,h.outer.col,one_smul,vecMulVec_mulVec] at hv
    funext i
    have ht : (B *ᵥ r) i = r i * (l ⬝ᵥ B *ᵥ r) := congrFun hv i
    rw [ht,mul_comm]; rfl
  simp only [← vecMul_vecMul,h.outer.row,one_smul,vecMul_vecMulVec] at hw
  rw [avg,dotProduct_mulVec]
  exact hw.symm

omit [DecidableEq I] in
theorem Rays.value (h : Rays A x l r) : avg l r A = x := by
  rw [avg,h.col,dotProduct_smul,h.unit,smul_eq_mul,mul_one]

theorem exp_rays [Nonempty I] (ha : Positive (exp A)) :
    ∃ x l r, ∃ a : ℝ, 0 < a ∧ Rays A x l r ∧
      Tendsto (fun n : ℕ => (a ^ n)⁻¹ • exp A ^ n) atTop (𝓝 (vecMulVec r l)) := by
  obtain ⟨a,l,r,ha',hr⟩ := rays ha
  have hh := hr.transfer ha ha' (Commute.refl A).exp_right
  exact ⟨_,_,_,a,ha',hh,hr.normalize ha ha'⟩

end XY.Square.Perron
