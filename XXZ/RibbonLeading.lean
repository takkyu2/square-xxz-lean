module

public import XXZ.RibbonRoot

/-!
# Control of the first nonzero analytic coefficient by projection onto the real axis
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

theorem leading (ha : AnalyticAt ℂ F 0) (h : ¬∀ᶠ z in 𝓝 (0:ℂ), F z = 0)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, 0 ≤ (F x).re ∧ (F x).im = 0)
    (hp : ∀ᶠ z : ℂ in 𝓝 0, (F z).re ≤ (F z.re).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, c*x^2 ≤ (F x).re := by
  obtain ⟨n,g,hg,hg0,he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  simp only [sub_zero,smul_eq_mul] at he
  have hl (z : ℂ) : Tendsto (fun x : ℝ => (x:ℂ)*z) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).continuousWithinAt
      (s:=Set.Ioi 0) |>.tendsto.mul_const z
  have hc := hg.continuousAt.tendsto
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by simpa using hl 1
  have hpos : 0 < (g 0).re := by
    have hu : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ (g x).re ∧ (g x).im = 0 := by
      filter_upwards [ht.eventually he,hr.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with x hx hx' hx0
      have hx0 : 0 < x := hx0
      rw [hx,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at hx'
      exact ⟨nonneg_of_mul_nonneg_right hx'.1 (pow_pos hx0 _),
        (mul_eq_zero.mp hx'.2).resolve_left (pow_pos hx0 _).ne'⟩
    have hu' := hc.comp ht
    have hi : (g 0).im = 0 :=
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu') (tendsto_const_nhds.congr' (hu.mono fun _ hq => hq.2.symm))
    exact (ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hu') (hu.mono fun _ hq => hq.1)).lt_of_ne fun hn =>
      hg0 (Complex.ext hn.symm hi)
  have hn : n ≤ 2 := by
    by_contra! hn
    obtain ⟨z,hz,hu⟩ := turn hn
    have hh : Tendsto (fun x : ℝ => ((x*z.re:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hl z.re
    refine (mul_lt_of_lt_one_left hpos hu).not_ge
      (le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hc.comp (hl z))) ((Complex.continuous_re.continuousAt.tendsto.comp (hc.comp hh)).const_mul (z.re^n)) ?_)
    filter_upwards [(hl z).eventually hp,(hl z).eventually he,hh.eventually he,
        self_mem_nhdsWithin] with x hx h₁ h₂ h₀
    have h₀ : 0 < x := h₀
    rw [h₁,Complex.re_ofReal_mul,h₂,mul_pow,hz,mul_one,← Complex.ofReal_pow,
      ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_pow,mul_assoc] at hx
    exact le_of_mul_le_mul_left hx (pow_pos h₀ n)
  refine ⟨(g 0).re/2,by positivity,?_⟩
  filter_upwards [ht.eventually he,self_mem_nhdsWithin,
    (Complex.continuous_re.continuousAt.tendsto.comp (hc.comp ht)).eventually (lt_mem_nhds (half_lt_self hpos)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with x hx h₀ hu hx'
  have h₀ : 0 < x := h₀
  rw [hx,← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_comm]
  exact mul_le_mul (pow_le_pow_of_le_one h₀.le (le_of_lt hx') hn) (le_of_lt hu)
    (by positivity) (by positivity)

end XY.Square.Ribbon
