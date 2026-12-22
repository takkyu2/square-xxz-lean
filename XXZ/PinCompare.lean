module

public import XXZ.PinOffer
public import XXZ.LeeSlope

/-!
# Taking the exterior volume limit first
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {ι : Type*} {U : Ultrafilter ι}

namespace Net

variable (q : Net U p)

theorem recover (n : ℕ) (hs : 0 < s) (hω : TI ω) :
    ∃ u : Table (Site n), Valid u ∧ volume n * q.point * s ≤ offer n s ω p u := by
  choose! u hu using fun (i : ι) (hi : Zone (q.z i).1 (q.z i).2.1) (hn : n ≤ q.L i) =>
    finite_offer hi hs hn hω
  have he := (q.zone.and (q.far.eventually (eventually_ge_atTop n))).mono
    fun i hi => hu i hi.1 hi.2
  obtain ⟨v,hv,ht⟩ := (valid_compact (Site n)).ultrafilter_le_nhds' (U.map u)
    (he.mono fun i hi => hi.1)
  refine ⟨v,hv,?_⟩
  have hh := ((offer_cont n s ω).tendsto (p,v)).comp (q.tends.prodMk_nhds
    (show Tendsto u U (𝓝 v) from ht))
  by_contra! hh'
  obtain ⟨D,hD,hd⟩ := exists_between ((div_lt_iff₀ hs).mpr hh')
  rw [← q.fixed n] at hd
  have hr := (q.whole.order (q.patch_tests n)).above hd hs
  obtain ⟨i,hi,h₁,h₂⟩ := (he.and (hr.and
    (hh.eventually (gt_mem_nhds ((div_lt_iff₀ hs).mp hD))))).exists
  exact h₂.not_ge ((mul_le_mul_of_nonneg_right h₁.le hs.le).trans hi.2)

theorem compare (n : ℕ) (hs : 0 < s) (hω : TI ω) :
    Ray.low p.1 p.2.1 p.2.2 s n / volume n ≤
      densityEnergy p.1 p.2.1 p.2.2 ω - s * q.point + surface p / (n+3:ℝ) := by
  obtain ⟨u,hu,he⟩ := q.recover n hs hω
  obtain ⟨v,hv⟩ := ground_low p.1 p.2.1 p.2.2 s n
  have hl := hv.le_total (valid_full hu)
  unfold offer at he
  rw [div_le_iff₀ (volume_pos n),add_mul,
    show surface p / (n+3:ℝ) * volume n = surface p * (n+3:ℝ) by rw [volume_eq]; field_simp]
  linarith only [he,hl]

theorem upper (ht : 0 < p.1) : q.point ≤ magnetization p := by
  apply ge_of_tendsto (zero_slope p.1 p.2.1 p.2.2)
  obtain ⟨ω,hω⟩ := ti_exists p.1 p.2.1 p.2.2
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he := (tilted_limit ht p.2.1 p.2.2 hs'.le).neg
  have hz : Tendsto (fun n : ℕ => surface p / (n+3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hh : -tilt p.1 p.2.1 p.2.2 s ≤
      densityEnergy p.1 p.2.1 p.2.2 ω - s*q.point + 0 := by
    apply le_of_tendsto_of_tendsto he (hz.const_add _)
    filter_upwards with n
    simpa only [neg_neg] using q.compare n hs' hω.1
  rw [hω.pressure] at hh
  apply (le_div_iff₀ hs').mpr
  linarith only [hh]

end Net

end XY.Square.Pin
