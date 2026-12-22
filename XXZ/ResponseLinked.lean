module

public import XXZ.ResponseSign
public import XXZ.TetherCircle

/-!
# The mixed creation and annihilation inequality at zero temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}
open Perron Tether
variable {M N R : Rop L} {v w₁ : SwapTail.Test (Site L)} {p : Parameters}

theorem link_trace (h : Upper.Good (embed M)) (i j : Site L) :
    (M * atom i true).trace * (M * atom j false).trace ≤ (M * Tether.pair i j).trace * M.trace := by
  have he := trace_sign h good_one i j true false
  simp only [signed,ite_true,Bool.false_eq_true,ite_false,mul_neg,mul_one,mul_add,
    Matrix.mul_smul,neg_mul,trace_add,trace_neg,trace_smul,smul_eq_mul,
    ← embed_atom,← map_mul,embed_trace,Complex.mul_im,Complex.mul_re,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at he
  rw [Tether.pair,← mul_assoc]
  linarith only [he]

theorem link_limit (h : Upper.Good (exp (embed M))) (hr : Leader M x v w₁) :
    Tether.Linked v w₁ := by
  obtain ⟨a,ha,ht⟩ := hr.approach
  let Z := fun n : ℕ => (a^n)⁻¹ • exp M ^ n
  have hh (A : Rop L) : Tendsto (fun n => (Z n * A).trace) atTop (𝓝 (Perron.avg v w₁ A)) := by
    rw [← outer_insert]
    have hc : Continuous (Matrix.trace : Rop L → ℝ) :=
      (traceLinearMap _ ℝ ℝ).continuous_of_finiteDimensional
    exact hc.continuousAt.tendsto.comp (ht.mul_const _)
  intro i j
  have he := (hh (Tether.pair i j)).mul (hh 1)
  rw [show Perron.avg v w₁ 1 = 1 by rw [Perron.avg,one_mulVec,hr.unit],mul_one] at he
  refine le_of_tendsto_of_tendsto ((hh (atom i true)).mul (hh (atom j false))) he ?_
  filter_upwards with n
  have hg : Upper.Good (embed (exp M^n)) := by rw [map_pow,embed_exp]; exact good_pow h n
  have hh' := mul_le_mul_of_nonneg_left (link_trace hg i j) (sq_nonneg ((a^n)⁻¹))
  simp only [Z,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_one]
  linarith only [hh']

theorem read_linked (h : Pin.Ready (embed M)) (hr : Leader M x v w₁) : Tether.Linked v w₁ :=
  link_limit (by simpa using h.good (s:=1) zero_le_one) hr

end XY.Square.Response
