module

public import XXZ.CornerRule

/-!
# One-sided continuity of the maximal transverse moment up to the Néel point
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Corner

open Finset CellOrder Pulse.Axis

variable {t K r s : ℝ} {ω η : State}

theorem left (ht : 0 < t) (hk : 0 < K) (hu : K ≤ 2*t) (hw : Minimizes t K (2*K) ω)
    (hc : condensate ω = (M t K (2*K))^2/4) : bz ω = 0 := by
  rcases hu.eq_or_lt with rfl|hl
  · linarith only [law ht hw,hc]
  exact plane_zero ht hk hl hw

theorem limit (ht : 0 < t) (hk : 0 ≤ K) (hu : K ≤ 2*t)
    {u r : ℕ → ℝ} (hp : ∀ i, 0 < u i) (hq : ∀ i, 0 ≤ r i) (hr : ∀ i, r i ≤ 2*u i)
    (hv : Tendsto u atTop (𝓝 t)) (hw : Tendsto r atTop (𝓝 K)) :
    Tendsto (fun i => M (u i) (r i) (2*r i)) atTop (𝓝 (M t K (2*K))) := by
  rcases hu.eq_or_lt with rfl|hl
  · have hK : 0 < 2*t := by positivity
    choose v he _ hc using fun i => maximal_condensate (u i) (r i) (2*r i)
    apply tendsto_of_subseq_tendsto
    intro f hf
    obtain ⟨w,g,_,hg,hg'⟩ := ti_subseq (m := v ∘ f) (fun i => (he _).1.1)
    have ha := (hv.comp hf).comp hg.tendsto_atTop
    have hb := (hw.comp hf).comp hg.tendsto_atTop
    have hm : Minimizes t (2*t) (2*(2*t)) w :=
      min_limit (ha.prodMk_nhds (hb.prodMk_nhds (hb.const_mul 2))) hg' (fun i => (he _).1)
    have hl := Instrument.pair_continuity ht ha hb hg' hm (fun _ => hp _) (fun _ => hq _)
      (fun _ => (he _).1)
    have hz : bz w = 0 := by
      obtain ⟨n,hn⟩ := eventually_atTop.1 (hb.eventually (lt_mem_nhds hK))
      have hs := tendsto_add_atTop_nat n
      have hj := Instrument.checker_continuity hK (ha.comp hs) (hb.comp hs) (hg'.comp hs)
        hm (fun _ => hp _) (fun i => hn _ (Nat.le_add_left n i)) (fun _ => (he _).1)
      exact tendsto_nhds_unique hj (tendsto_const_nhds.congr fun i =>
        (left (hp _) (hn _ (Nat.le_add_left n i)) (hr _) (he _).1 (hc _)).symm)
    have hm' := law ht hm
    rw [hz,add_zero] at hm'
    rw [hm'] at hl
    refine ⟨g,?_⟩
    simpa only [Function.comp_def,hc,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
      Real.sqrt_sq (M_nonneg _ _ _)] using (hl.const_mul 4).sqrt
  exact center_M_limit ht hk hl hp hq hv hw

theorem continuous_left :
    ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2 (2*p.2))
      {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2*p.1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hl := continuous_subtype_val.continuousAt.tendsto.comp hf
  exact ⟨id,limit p.2.1 p.2.2.1 p.2.2.2 (fun i => (f i).2.1)
    (fun i => (f i).2.2.1) (fun i => (f i).2.2.2)
    (continuous_fst.continuousAt.tendsto.comp hl)
    (continuous_snd.continuousAt.tendsto.comp hl)⟩

end XY.Square.Corner
