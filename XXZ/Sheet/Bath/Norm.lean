module

public import XXZ.Sheet.Bath.Size

/-!
# Euclidean operator bounds for real matrices

Rectangular contractions preserve the operator bounds of the small
auxiliary matrices. The bounds also persist after tensoring with an
arbitrary spectator system.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix
open scoped Kronecker

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def NormBound (M : Matrix X Y ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u : Y → ℝ, (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ c^2 * (u ⬝ᵥ u)

theorem norm_gram (M : Matrix X Y ℝ) (c : ℝ) :
    NormBound M c ↔ 0 ≤ c ∧ Rayleigh (-(Mᴴ * M)) (-(c^2)) := by
  simp only [NormBound,Rayleigh,neg_mulVec,dotProduct_neg,neg_mul,neg_le_neg_iff,
    ← mulVec_mulVec,conjTranspose_eq_transpose_of_trivial,dotProduct_mulVec,vecMul_transpose]

theorem SizeBound.norm {A : Mat X} {c : ℝ} (h : SizeBound A c) (hc : 0 ≤ c) :
    NormBound A c := by
  have hs (i : X) : ∑ j, |(Aᵀ * A) i j| ≤ c^2 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply (sum_le_sum (s := univ) (fun j _ =>
      abs_sum_le_sum_abs (fun k => A k i * A k j) univ)).trans
    rw [sum_comm]
    simp only [abs_mul, ← Finset.mul_sum]
    apply (sum_le_sum (s := univ) (fun k _ =>
      mul_le_mul_of_nonneg_left (h.1 k) (abs_nonneg (A k i)))).trans
    rw [← Finset.sum_mul,sq]
    exact mul_le_mul_of_nonneg_right (h.2 i) hc
  rw [norm_gram,conjTranspose_eq_transpose_of_trivial]
  have hG : SizeBound (Aᵀ * A) (c^2) := by
    refine ⟨hs,fun i => ?_⟩
    simpa only [show ∀ j, (Aᵀ * A) i j = (Aᵀ * A) j i from fun j => by
      simp [Matrix.mul_apply,mul_comm]] using hs i
  exact ⟨hc,hG.neg.lower⟩

namespace NormBound

variable {A : Matrix X Y ℝ} {B : Matrix Y Z ℝ} {c d : ℝ}

theorem mul (hA : NormBound A c) (hB : NormBound B d) : NormBound (A * B) (c*d) := by
  refine ⟨mul_nonneg hA.1 hB.1,fun u => ?_⟩
  rw [mul_pow,mul_assoc,← mulVec_mulVec]
  exact (hA.2 _).trans (mul_le_mul_of_nonneg_left (hB.2 u) (sq_nonneg _))

theorem contract [DecidableEq Y] (h : (1 - Aᴴ * A).PosSemidef) : NormBound A 1 := by
  refine ⟨zero_le_one,fun u => ?_⟩
  have ht := h.dotProduct_mulVec_nonneg u
  rw [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub,sub_nonneg,← mulVec_mulVec,
    conjTranspose_eq_transpose_of_trivial,dotProduct_mulVec,vecMul_transpose] at ht
  rw [one_pow,one_mul]
  exact ht

theorem compress {K : Mat Y} [DecidableEq X] [DecidableEq Y] (hK : NormBound K c)
    (U : Matrix X Y ℝ) (hU : (1 - Uᴴ * U).PosSemidef) :
    NormBound (U * K * Uᴴ) c := by
  have ht : NormBound Uᴴ 1 := contract (by
    rw [conjTranspose_conjTranspose]
    exact Reflection.contraction U hU)
  simpa only [one_mul,mul_one] using ((contract hU).mul hK).mul ht

theorem left (hA : NormBound A c) (Z : Type) [Fintype Z] [DecidableEq Z] :
    NormBound (A ⊗ₖ (1 : Mat Z)) c := by
  rw [norm_gram] at hA ⊢
  refine ⟨hA.1,?_⟩
  rw [conjTranspose_kronecker,conjTranspose_one, ← mul_kronecker_mul,Matrix.one_mul]
  have he : (-(Aᴴ * A)) ⊗ₖ (1 : Mat Z) = -((Aᴴ * A) ⊗ₖ (1 : Mat Z)) := by
    ext
    simp
  rw [← he]
  exact hA.2.left Z

theorem right (hA : NormBound A c) (Z : Type) [Fintype Z] [DecidableEq Z] :
    NormBound ((1 : Mat Z) ⊗ₖ A) c := by
  rw [norm_gram] at hA ⊢
  refine ⟨hA.1,?_⟩
  rw [conjTranspose_kronecker,conjTranspose_one, ← mul_kronecker_mul,Matrix.one_mul]
  have he : (1 : Mat Z) ⊗ₖ (-(Aᴴ * A)) = -((1 : Mat Z) ⊗ₖ (Aᴴ * A)) := by
    ext
    simp
  rw [← he]
  exact hA.2.right Z

theorem upper {M : Mat X} (h : NormBound M c) : Rayleigh (-M) (-c) := by
  intro u
  have hn : 0 ≤ u ⬝ᵥ u := sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hs : (u ⬝ᵥ (M *ᵥ u)) ^ 2 ≤ (u ⬝ᵥ u) * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ u (M *ᵥ u)
  have ht : (u ⬝ᵥ (M *ᵥ u)) ^ 2 ≤ (c * (u ⬝ᵥ u)) ^ 2 :=
    hs.trans ((mul_le_mul_of_nonneg_left (h.2 u) hn).trans_eq (by ring))
  rw [neg_mulVec,dotProduct_neg,neg_mul,neg_le_neg_iff]
  exact le_of_sq_le_sq ht (mul_nonneg h.1 hn)

theorem lower {M : Mat X} (h : NormBound M c) : Rayleigh M (-c) := by
  have hn : NormBound (-M) c := by
    simpa only [NormBound,neg_mulVec,neg_dotProduct,dotProduct_neg,neg_neg] using h
  simpa only [neg_neg] using hn.upper

end NormBound

end SquareBand.Bath
