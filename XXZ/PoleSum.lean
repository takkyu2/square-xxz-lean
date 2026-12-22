module

public import XXZ.PoleCut
public import XY.Kubo

/-!
# The two imaginary shifts give the same spectral filter as the optical kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B H : Op X}
  {L : ℕ} {t K u : ℝ} {ψ : Wave (Site L)}

def offset (H : Op X) (u : ℝ) := H + (Complex.I*u) • (1 : Op X)
def inverse (h : H.IsHermitian) (u : ℝ) :=
  resolve h (fun i => ((h.eigenvalues i:ℂ) + Complex.I*u)⁻¹)

theorem apart (x : ℝ) (hu : u ≠ 0) : (x:ℂ) + Complex.I * u ≠ 0 := by
  intro h
  apply hu
  simpa using congrArg Complex.im h

theorem offset_eq (h : H.IsHermitian) (u : ℝ) :
    offset H u = resolve h (fun i => (h.eigenvalues i:ℂ) + Complex.I*u) := by
  unfold offset
  conv_lhs => rw [← resolve_eq h,← resolve_one h,resolve_smul,resolve_add]
  simp only [mul_one]

theorem backward (h : H.IsHermitian) (hu : u ≠ 0) : inverse h u * offset H u = 1 := by
  simp only [inverse,offset_eq h,resolve_mul,inv_mul_cancel₀ (apart _ hu),resolve_one]

theorem forward (h : H.IsHermitian) (hu : u ≠ 0) : offset H u * inverse h u = 1 := by
  simp only [inverse,offset_eq h,resolve_mul,mul_inv_cancel₀ (apart _ hu),resolve_one]

theorem together (h : H.IsHermitian) (hu : 0 < u) :
    inverse h u + inverse h (-u) = (2:ℂ) • filterOp H u := by
  rw [inverse,inverse,resolve_add,resolve_filter h hu,resolve_smul]
  congr 1
  funext i
  let x := h.eigenvalues i
  have he : ((x:ℂ)+Complex.I*u)*((x:ℂ)+Complex.I*((-u:ℝ):ℂ)) = (x:ℂ)^2 + (u:ℂ)^2 := by
    rw [Complex.ofReal_neg,mul_neg,← sub_eq_add_neg,← sq_sub_sq,mul_pow,Complex.I_sq]
    ring
  simp only [Lines.kernel,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add]
  rw [← he,← one_div,← one_div,div_add_div _ _ (apart _ hu.ne') (apart _ (neg_ne_zero.mpr hu.ne')),
    ← mul_div_assoc]
  push_cast
  unfold x
  ring

omit [Fintype I] in
theorem shift_inj (d : Cut X I) (h : H.IsHermitian) (hu : u ≠ 0) :
    Function.Injective (carry d (offset H u)) := by
  have hi (M) : carry d (inverse h u) (carry d (offset H u) M) = M := by
    rw [carry_apply,carry_apply,restore,mulVec_mulVec,backward h hu,one_mulVec,Cut.pack_unpack]
  exact Function.LeftInverse.injective hi

end XY.Square.Poles
