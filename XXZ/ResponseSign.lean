module

public import XXZ.ResponseInsert

/-!
# Rayleigh sign from a single imaginary auxiliary insertion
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

theorem half_sign {p q : ℂ} (h : ∀ z : ℂ, 0 ≤ z.im → p + z*q ≠ 0) :
    (q * conj p).im ≤ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  by_contra! ht
  have hu : 0 ≤ (-(p/q)).im := by
    rw [Complex.neg_im,Complex.div_im]
    rw [Complex.mul_im,Complex.conj_re,Complex.conj_im] at ht
    apply neg_nonneg.mpr
    rw [← sub_div]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    linarith
  exact h _ hu (by rw [neg_mul,div_mul_cancel₀ _ hq,add_neg_cancel])

theorem good_pulse (i : X) (b : Bool) (hz : 0 ≤ z.im) :
    Upper.Good (1 + z • signed i b) := by
  simpa [pulse] using (ladder_line i b (s:=1) zero_le_one).good _ hz

theorem trace_sign (hu : Upper.Good U) (hv : Upper.Good V) (i j : X) (b c : Bool) :
    ((U * signed i b * V * (1 + Complex.I • signed j c)).trace *
      conj ((U * V * (1 + Complex.I • signed j c)).trace)).im ≤ 0 := by
  let B := 1 + Complex.I • signed j c
  have hb : Upper.Good B := good_pulse _ _ (by simp)
  have hl (P : Op X) : Tendsto (fun r => test X r P) (𝓝[<] (1:ℝ)) (𝓝 P.trace) := by
    rw [← test_one]
    exact ((test_cont X).clm_apply continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
    ((hl (U*signed i b*V*B)).mul (Complex.continuous_conj.continuousAt.tendsto.comp
      (hl (U*V*B))))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin]
    with r hr hr'
  apply half_sign
  intro z hz
  have he := test_ne hr hr' (((hu.mul (good_pulse i b hz)).mul hv).mul hb)
  simpa only [mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,map_add,map_smul,
    smul_eq_mul,Function.comp_apply] using he

end XY.Square.Response
