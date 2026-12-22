module

public import XXZ.PerronRays

/-!
# Removing a common rank-one component of a transfer matrix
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

theorem Rays.scale (h : Rays A x l r) (a : ℝ) : Rays (a • A) (a*x) l r :=
  ⟨h.left,h.right,h.unit,by rw [smul_mulVec,h.col,smul_smul],
    by rw [vecMul_smul,h.row,smul_smul]⟩

theorem Rays.outer (h : Rays A x l r) : Rays (vecMulVec r l) 1 l r := by
  refine ⟨h.left,h.right,h.unit,?_,?_⟩
  · rw [vecMulVec_mulVec,h.unit,MulOpposite.op_one,one_smul,one_smul]
  rw [vecMul_vecMulVec,h.unit]

theorem Rays.peel (h : Rays A 1 l r) (δ : ℝ) :
    Rays (A - δ • vecMulVec r l) (1-δ) l r := by
  refine ⟨h.left,h.right,h.unit,?_,?_⟩
  · rw [sub_mulVec,smul_mulVec,h.col,h.outer.col,one_smul,sub_smul,one_smul]
  rw [vecMul_sub,vecMul_smul,h.row,h.outer.row,one_smul,sub_smul,one_smul]

theorem minor (ha : Positive A) (B : Matrix I I ℝ) : ∃ δ : ℝ,
    0 < δ ∧ δ < 1 ∧ NN (A - δ • B) := by
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, δ * B i j < A i j := by
    simp only [eventually_all]
    intro i j
    have h : 0 * B i j < A i j := by rw [zero_mul]; exact ha i j
    exact (continuousAt_id.mul continuousAt_const).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds h)
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hu : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,hd,hl,hh'⟩ := (he.and (hu.and hh)).exists
  exact ⟨δ,hd,hl,fun i j => sub_nonneg.mpr (hh' i j).le⟩

variable [DecidableEq I]

theorem Rays.col_pow (h : Rays A x l r) (n : ℕ) : A^n *ᵥ r = x^n • r := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,h.col,smul_smul,pow_succ]

theorem Rays.remain (h : Rays A 1 l r) (δ : ℝ) (n : ℕ) :
    (A - δ • vecMulVec r l)^n = A^n - (1-(1-δ)^n) • vecMulVec r l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_sub,Matrix.mul_smul,mul_vecMulVec,(h.peel δ).col_pow,smul_vecMulVec,ih,
      sub_mul,Matrix.smul_mul,vecMulVec_mul,h.row,one_smul,pow_succ (1-δ),pow_succ A]
    module

end XY.Square.Perron
