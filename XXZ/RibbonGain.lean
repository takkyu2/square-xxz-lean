module

public import XXZ.RibbonLeading

/-!
# A nonconstant strip response has at least quadratic gain above its minimum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}

theorem gain_zero (h : Lift band f) (hz : f 0 = 0) (hp : ∀ x, 0 ≤ f x) (hy : 0 < f y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, c*x^2 ≤ f x := by
  obtain ⟨F,hd,hu,he⟩ := h
  have hr (x : ℝ) := he x (real_in x)
  have h0 : F 0 = 1 := by simpa [hz] using hr 0
  have ha := hd.analyticOnNhd band_open
  have hn : ¬∀ᶠ z in 𝓝 (0:ℂ), F z - 1 = 0 := by
    intro hh
    have h' : F =ᶠ[𝓝 0] (fun _ => 1) := hh.mono fun _ hi => sub_eq_zero.mp hi
    have hc := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      band_convex.isPreconnected zero_in h' (real_in y)
    change F y = 1 at hc
    rw [hr y,Complex.ofReal_eq_one] at hc
    exact (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*f y)).ne' hc
  have hp' (x : ℝ) : 0 ≤ (F x-1).re ∧ (F x-1).im = 0 := by
    simp only [hr,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.sub_im,
      Complex.ofReal_im,Complex.one_im,sub_self,and_true,sub_nonneg,Real.one_le_exp_iff]
    exact mul_nonneg (by norm_num) (hp x)
  have hm : ∀ᶠ z : ℂ in 𝓝 0, (F z-1).re ≤ (F z.re-1).re := by
    filter_upwards [band_open.mem_nhds zero_in] with z h
    rw [Complex.sub_re,Complex.sub_re,hr,Complex.ofReal_re]
    exact sub_le_sub ((Complex.re_le_norm _).trans (hu _ h)) le_rfl
  obtain ⟨c,hc,hx⟩ := leading ((ha _ zero_in).sub analyticAt_const) hn
    (Eventually.of_forall hp') hm
  have ht : Tendsto (fun x : ℝ => F x) (𝓝[>] 0) (𝓝 1) := by
    simpa [h0,Function.comp_def] using ((ha _ zero_in).continuousAt.tendsto.comp
      (show Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) from by
        simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).continuousWithinAt
          (s:=Set.Ioi 0) |>.tendsto))
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [hx,ht.norm.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))]
    with x hx ht
  change c*x^2 ≤ (F x-1).re at hx
  change ‖F x‖ < 2 at ht
  rw [hr x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at ht
  rw [hr,Complex.sub_re,Complex.ofReal_re,Complex.one_re] at hx
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*f x))) (Real.exp_pos (2*f x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hb
  nlinarith [mul_le_mul_of_nonneg_right ht.le (hp x)]

theorem gain (h : Lift band f) (hp : ∀ x, f 0 ≤ f x) (hy : f 0 < f y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, c*x^2 ≤ f x - f 0 :=
  gain_zero (h.shift (f 0)) (sub_self _) (fun x => sub_nonneg.mpr (hp x)) (sub_pos.mpr hy)

end XY.Square.Ribbon
