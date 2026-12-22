module

public import XXZ.SourcesMean

/-!
# The transverse response has the sign of the applied field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

theorem sign_trace (h : Upper.Good H) (i : Site L) :
    ((H * ladder i false).trace * conj H.trace).im ≤ 0 := by
  have hl (U : Op (Site L)) :
      Tendsto (fun r => Pin.test (Site L) r U) (𝓝[<] (1:ℝ)) (𝓝 U.trace) := by
    rw [← test_one]
    exact ((test_cont _).clm_apply continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
    ((hl _).mul (Complex.continuous_conj.continuousAt.tendsto.comp (hl _)))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin]
    with r hr hr'
  apply half_sign
  intro z hz
  have he := test_ne hr hr' (h.mul (good_pulse i false hz))
  simpa only [mul_add,mul_one,Matrix.mul_smul,map_add,map_smul,smul_eq_mul,Function.comp_apply,
    signed,Bool.false_eq_true,ite_false] using he

theorem sign_cold (ha : H.IsHermitian) (h : Pin.Ready H) (i : Site L) :
    (cold ha (ladder i false)).im ≤ 0 := by
  apply le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (cold_limit ha _))
  filter_upwards with n
  have he := sign_trace (good_pow (by simpa using h.good (s:=1) zero_le_one :
    Upper.Good (exp H)) n) i
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im] at he
  simp only [Function.comp_apply,traceRatio,Complex.div_im,← sub_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  linarith

theorem moment_sign (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (X : κ → ℝ)
    (hy : 0 ≤ Y) (i : Site L) : (moment p s P X Y i false).im ≤ 0 :=
  sign_cold _ (drive_ready hp hs P X (fun j => by simpa using (show 0 ≤ Y j from hy j))) i

end XY.Square.Sources
