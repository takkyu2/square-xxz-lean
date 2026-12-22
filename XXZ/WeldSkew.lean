module

public import XXZ.WeldPrice
public import XXZ.Sheet.Reflection.Completion

/-!
# The skew correction for vertical moves on a common row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H G N J : Matrix I I ℝ}

omit [DecidableEq I] in
theorem trans_trace (h : H.PosSemidef) (J : Matrix I I ℝ) :
    trace (H * Jᴴ) = trace (H * J) := by
  have ht := trace_conjTranspose (H * J)
  rw [conjTranspose_mul,h.isHermitian.eq,trace_mul_comm,star_trivial] at ht
  exact ht

omit [DecidableEq I] in
theorem skew_zero (h : H.PosSemidef) (hJ : Jᴴ = -J) : trace (H * J) = 0 := by
  have ht := trans_trace h J
  rw [hJ,Matrix.mul_neg,trace_neg] at ht
  linarith

theorem schur_line (h : H.PosSemidef) (hg : G.PosSemidef) (hn : N.PosSemidef)
    (he : N * G = 1) (J : Matrix I I ℝ) (r : ℝ) :
    2*r*trace (H*J) ≤ trace (H*(Jᴴ*N*J)) + r^2 * trace (H*G) := by
  have hv : G*N = 1 := mul_eq_one_comm.mp he
  have ht := SquareBand.Reflection.trace_nonneg h (hn.conjTranspose_mul_mul_same (J - r • G))
  have hm : (J - r • G)ᴴ * N * (J - r • G) =
      Jᴴ*N*J - r • Jᴴ - r • J + (r*r) • G := by
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hg.isHermitian.eq,Matrix.sub_mul,
      Matrix.smul_mul,hv,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_assoc Jᴴ N G,
      he,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_sub,smul_smul]
    abel
  rw [hm] at ht
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,trace_sub,trace_add,trace_smul,
    smul_eq_mul,trans_trace h J] at ht
  linarith only [ht]

theorem quadratic_min {d x R : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ R)
    (h : ∀ r : ℝ, 2*r*x ≤ R+r^2*d) : x^2 ≤ d*R := by
  rcases hd.eq_or_lt with he|he
  · subst d
    by_cases hx : x = 0
    · simp [hx]
    have ht := h ((R+1)/x)
    rw [mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ hx] at ht
    linarith
  have ht := h (x/d)
  field_simp at ht
  linarith

theorem schur (h : H.PosSemidef) (hg : G.PosSemidef) (hn : N.PosSemidef)
    (he : N * G = 1) (J : Matrix I I ℝ) {d : ℝ} (hd : trace (H*G) ≤ d) :
    trace (H*J)^2 ≤ d*trace (H*(Jᴴ*N*J)) := by
  refine quadratic_min ((SquareBand.Reflection.trace_nonneg h hg).trans hd)
    (SquareBand.Reflection.trace_nonneg h (hn.conjTranspose_mul_mul_same J)) (fun r => ?_)
  exact (schur_line h hg hn he J r).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))

def adjust (s : ℝ) (A B K : Matrix I I ℝ) := s • A - s⁻¹ • B + K

omit [DecidableEq I] in
theorem adjust_trace (h : H.PosSemidef) (s : ℝ) (A B : Matrix I I ℝ)
    {K : Matrix I I ℝ} (hk : Kᴴ = -K) :
    trace (H * adjust s A B K) = s*trace (H*A) - trace (H*B)/s := by
  rw [adjust,Matrix.mul_add,trace_add,skew_zero h hk,add_zero,Matrix.mul_sub,trace_sub,
    Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,div_eq_inv_mul]

omit [DecidableEq I] in
theorem adjust_nonneg (h : H.PosSemidef) (hn : N.PosSemidef) (J : Matrix I I ℝ) :
    0 ≤ trace (H*(Jᴴ*N*J)) :=
  SquareBand.Reflection.trace_nonneg h (hn.conjTranspose_mul_mul_same J)

end XY.Square.Weld
