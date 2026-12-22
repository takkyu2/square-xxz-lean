module

public import XXZ.ResponseCascade
public import XXZ.OscComm

/-!
# A dimension-independent tilted trace bound for words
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

theorem val_bound (v : Wave X) (A : Op X) : ‖ev v A‖ ≤ ‖A‖ * mass v := by
  let u : EuclideanSpace ℂ (Config X) := WithLp.toLp 2 v
  have h : ev v A = inner ℂ u (toEuclideanCLM (𝕜 := ℂ) (n := Config X) A u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  apply (mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℂ) (n := Config X) A).le_opNorm u)
    (norm_nonneg u)).trans
  rw [l2_opNorm_toEuclideanCLM,mul_left_comm,← sq,EuclideanSpace.norm_sq_eq]
  exact le_rfl

theorem taps_norm (d : Word X) : ‖taps d‖ ≤ 2^d.length := by
  induction d with
  | nil => simp [taps]
  | cons k d ih =>
    have he : ‖arm k.1 k.2‖ ≤ 1 := by
      simp only [arm,norm_smul,Complex.norm_I,one_mul]
      cases k.2
      · exact Selection.ladder_op_norm _ _
      · simpa [signed] using Selection.ladder_op_norm k.1 true
    have hh : ‖1 + arm k.1 k.2‖ ≤ 2 := by
      refine (norm_add_le ..).trans ?_
      rw [norm_one]
      linarith
    rw [List.length_cons,pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul hh ih (norm_nonneg _) (by norm_num))

theorem trace_exp (ha : A.IsHermitian) : (exp A).trace ≠ 0 := by
  have he : (exp A).trace = (∑ i, (Real.exp (ha.eigenvalues i) : ℝ) : ℝ) := by
    conv_lhs => rw [← one_smul ℂ A,← Complex.ofReal_one,resolve_exp ha,trace_resolve_one]
    simp
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

theorem center (ha : A.IsHermitian) (B : Op X) : ‖ratio (exp A) B‖ ≤ ‖B‖ := by
  rw [ratio,norm_div,div_le_iff₀ (norm_pos_iff.mpr (trace_exp ha)),
    ← one_smul ℂ A,← Complex.ofReal_one,resolve_exp ha,trace_resolve,trace_resolve_one]
  simp only [one_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty),mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm ‖B‖]
  exact mul_le_mul_of_nonneg_left ((val_bound _ _).trans_eq (by rw [mode_unit,mul_one]))
    (Real.exp_pos _).le

theorem Family.six (h : Family J) (hz : z ∈ small)
    (hn : (J z).trace ≠ 0) (d : Word X) : ‖ratio (J z) (taps d)‖ ≤ 6^d.length := by
  obtain ⟨H,hH,he⟩ := h.zero
  have h₀ : (J 0).trace ≠ 0 := by rw [he]; exact trace_exp hH
  refine (h.ratio_bound hz hn h₀ d).trans ?_
  rw [he,show (6:ℝ)=3*2 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_left ((center hH _).trans (taps_norm _)) (by positivity)

end XY.Square.Response
