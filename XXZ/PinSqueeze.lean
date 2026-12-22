module

public import XXZ.PinLimit

/-!
# A single response for arbitrary radii in a positive compact interval
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {ι : Type*} {U : Ultrafilter ι} {g : ι → ℝ → ℝ} {R : ℝ × ι → ℝ}

theorem Ordered.tend (h : Ordered U g a) (hd : 0 < d) (hD : 0 < D)
    (hr : ∀ᶠ i in stages U, R i ∈ Set.Icc d D) :
    Tendsto (fun i => g i.2 (i.1 * R i)) (stages U) (𝓝 (slope U g)) := by
  have hpos := (stage_small U).eventually self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have he : ∀ᶠ i in stages U, b < g i.2 (i.1 * d) := by
      rw [stages,eventually_curry_iff]
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact h.above hb (mul_pos hs hd)
    filter_upwards [he,hpos,hr,(stage_late U).eventually h] with i hi hs hy hg
    exact hi.trans_le (hg.2 (mul_pos hs hd) (mul_pos hs (hd.trans_le hy.1))
      (mul_le_mul_of_nonneg_left hy.1 (le_of_lt hs)))
  intro b hb
  obtain ⟨s,hs,hu⟩ := h.below hb
  have he : ∀ᶠ i in stages U, i.1 < s / D :=
    ((stage_small U).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (div_pos hs hD))
  filter_upwards [he,hpos,hr,(stage_late U).eventually (h.and hu)] with i hi hx hy hg
  exact lt_of_le_of_lt (hg.1.2 (mul_pos hx (hd.trans_le hy.1)) hs
    ((mul_le_mul_of_nonneg_left hy.2 (le_of_lt hx)).trans ((lt_div_iff₀ hD).mp hi).le)) hg.2

theorem Ordered.tend_const (h : Ordered U g a) (hd : 0 < d) :
    Tendsto (fun i => g i.2 (i.1 * d)) (stages U) (𝓝 (slope U g)) :=
  h.tend hd hd (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

theorem Ordered.limit (h : Ordered U g a) :
    Tendsto (fun i => g i.2 i.1) (stages U) (𝓝 (slope U g)) := by
  simpa using h.tend_const zero_lt_one

theorem Ordered.approx (h : Ordered U g a) (hd : 0 < d)
    (hr : ∀ᶠ i in stages U, R i ∈ Set.Icc d 1) {p : ℝ × ι → ℝ}
    (he : ∀ᶠ i in stages U, |p i - g i.2 (i.1 * R i)| ≤ i.1/R i) :
    Tendsto p (stages U) (𝓝 (slope U g)) := by
  have hv : Tendsto (fun i : ℝ × ι => i.1/d) (stages U) (𝓝 0) := by
    simpa using ((stage_small U).mono_right nhdsWithin_le_nhds).div_const d
  have hh := h.tend hd zero_lt_one hr
  have ht : ∀ᶠ i in stages U, |p i - g i.2 (i.1 * R i)| ≤ i.1/d := by
    filter_upwards [he,hr,(stage_small U).eventually self_mem_nhdsWithin] with i hi hy hx
    exact hi.trans (div_le_div_of_nonneg_left (le_of_lt hx) hd hy.1)
  have h₁ := hh.sub hv
  have h₂ := hh.add hv
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [ht] with i hi using by linarith only [(abs_le.mp hi).1]
  filter_upwards [ht] with i hi using by linarith only [(abs_le.mp hi).2]

end XY.Square.Pin
