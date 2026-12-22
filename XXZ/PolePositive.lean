module

public import XXZ.PoleForm
public import XXZ.PoleFactor

/-!
# Positivity of the reflected resolvent without a faithfulness assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ} {F G : Matrix ι ι ℂ → Matrix ι ι ℂ}

theorem CutForm.stable (hf : CutForm F) (hp : P.PosSemidef) (hz : F P = 0)
    {X} (hx : X ∈ ideal P) : F X ∈ ideal P := by
  obtain ⟨C,rfl⟩ := hx
  refine factor fun v hv => ?_
  have hh := (hf.support hp v hv).2 (by rw [hz,zero_mulVec,dotProduct_zero]) C
  rwa [hz,Matrix.mul_zero,sub_zero] at hh

theorem CutForm.positive (hf : CutForm F) (hp : P.PosSemidef) (hz : F P = 0)
    (hs : ∀ Y, trace (F Y * P) = 0) (C) :
    0 ≤ (trace (F (C*P) * Cᴴ * P)).re := by
  have hh := Mirror.trace_nonneg (hf.diffuse hp C) hp
  have he : trace (C * F (P * Cᴴ) * P) = conj (trace (F (C*P) * Cᴴ * P)) := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,← hf.reflect,conjTranspose_mul,hp.isHermitian.eq,
      trace_mul_cycle, Matrix.mul_assoc]
  simp only [hz,Matrix.mul_zero,sub_zero,Matrix.sub_mul,trace_sub,hs,he,Complex.sub_re,
    Complex.zero_re,Complex.conj_re] at hh
  linarith only [hh]

theorem pure_term (hp : P.PosSemidef) (C : Matrix ι ι ℂ) (u : ℝ) :
    (trace (((Complex.I * u) • (C*P)) * Cᴴ * P)).re = 0 := by
  have he : conj (trace (C * P * Cᴴ * P)) = trace (C * P * Cᴴ * P) := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,trace_mul_cycle,Matrix.mul_assoc,Matrix.mul_assoc]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_assoc,Complex.I_mul_re,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,show (trace (C * P * Cᴴ * P)).im = 0 by linarith,mul_zero,neg_zero]

/-- Apply this to the shifted Hamiltonian in the packed basis. -/
theorem CutForm.response (hf : CutForm F) (hp : P.PosSemidef) (hz : F P = 0)
    (hs : ∀ Y, trace (F Y * P) = 0) {u : ℝ}
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (ht : ∀ X, T X = F X + (Complex.I*u) • X)
    (hi : Function.Injective T) {A X} (he : T X = A * P) :
    0 ≤ (trace (X * (P * A)ᴴ)).re := by
  have hv (Y) (hy : Y ∈ ideal P) : T Y ∈ ideal P := by
    rw [ht]
    exact (ideal P).add_mem (hf.stable hp hz hy) ((ideal P).smul_mem _ hy)
  obtain ⟨C,rfl⟩ := inverse_invariant (ideal P) T hv hi (x:=X) ⟨A,he⟩
  have hh := hf.positive hp hz hs C
  have hw := trace_conjTranspose (C*P * (P * A)ᴴ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,
    Matrix.mul_assoc,trace_mul_comm P,← Matrix.mul_assoc,← he,ht,Matrix.add_mul,Matrix.add_mul,
    trace_add] at hw
  apply_fun Complex.re at hw
  rw [Complex.star_def,Complex.conj_re,Complex.add_re,pure_term hp,add_zero] at hw
  exact hh.trans_eq hw

end XY.Square.Poles
