module

public import XXZ.AxisAway
public import XXZ.CornerLeft

/-!
# The continuous total order intensity, including passage through the isotropic center
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

def intensity (ω : State) := condensate ω + bz ω

theorem from_left (ht : 0 < t) (hk : 0 ≤ K) (hu : K ≤ 2*t) (hw : Minimizes t K (2*K) ω) :
    intensity ω = (M t K (2*K))^2/4 := by
  rcases hu.eq_or_lt with rfl|hl
  · exact Corner.law ht hw
  rw [intensity,away_bz ht (.inl (by rwa [abs_of_nonneg hk])) hw,add_zero]
  exact (Pulse.center_agreement ht hk hl).M_sq hw

theorem unique (ht : 0 < t) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (he : Minimizes t K (2*K) η) : intensity ω = intensity η := by
  rcases le_or_gt K (2*t) with hl|hr
  · exact (from_left ht hk hl hw).trans (from_left ht hk hl he).symm
  rw [intensity,intensity,no_bec ht hr hw,no_bec ht hr he,Pulse.Axis.common ht hr hw he]

theorem intensity_limit (ht : 0 < t) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    {z : ℕ → ℝ × ℝ} {v : ℕ → State} (hz : Tendsto z atTop (𝓝 (t,K)))
    (hp : ∀ i, 0 < (z i).1) (hq : ∀ i, 0 ≤ (z i).2)
    (hm : ∀ i, Minimizes (z i).1 (z i).2 (2*(z i).2) (v i)) :
    Tendsto (fun i => intensity (v i)) atTop (𝓝 (intensity ω)) := by
  have ha := continuous_fst.continuousAt.tendsto.comp hz
  have hb := continuous_snd.continuousAt.tendsto.comp hz
  rcases hk.eq_or_lt with rfl|hk
  · have hlt : (0:ℝ) < 2*t := by positivity
    rw [from_left ht le_rfl hlt.le hw]
    apply (((center_M_limit ht le_rfl hlt hp hq ha hb).pow 2).div_const 4).congr'
    filter_upwards [((ha.const_mul 2).sub hb).eventually (lt_mem_nhds (sub_pos.mpr hlt))] with i hi
    exact (from_left (hp i) (hq i) (sub_pos.mp hi).le (hm i)).symm
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hb.eventually (lt_mem_nhds hk))
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨η,g,_,hg,he⟩ := ti_subseq (m := v ∘ f) (fun _ => (hm _).1)
  have hl := hf.comp hg.tendsto_atTop
  have ha' := ha.comp hl
  have hb' := hb.comp hl
  have hu : Minimizes t K (2*K) η :=
    min_limit (ha'.prodMk_nhds (hb'.prodMk_nhds (hb'.const_mul 2))) he (fun _ => hm _)
  rw [unique ht hk.le hw hu]
  have hi := Instrument.pair_continuity ht ha' hb' he hu (fun _ => hp _) (fun _ => hq _)
    (fun _ => hm _)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hl.eventually (eventually_ge_atTop n))
  have hs := tendsto_add_atTop_nat j
  have hh := Instrument.checker_continuity hk (ha'.comp hs) (hb'.comp hs) (he.comp hs)
    hu (fun _ => hp _) (fun i => hn _ (hj _ (Nat.le_add_left j i))) (fun _ => hm _)
  exact ⟨g ∘ (· + j),(hi.comp hs).add hh⟩

theorem continuous (v : ℝ × ℝ → State) (hv : ∀ p, Minimizes p.1 p.2 (2*p.2) (v p)) :
    ContinuousOn (fun p => intensity (v p)) {p | 0 < p.1 ∧ 0 ≤ p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hh := continuous_subtype_val.continuousAt.tendsto.comp hf
  exact ⟨id,intensity_limit p.2.1 p.2.2 (hv _) hh (fun i => (f i).2.1)
    (fun i => (f i).2.2) (fun _ => hv _)⟩

end XY.Square.EasyAxis
