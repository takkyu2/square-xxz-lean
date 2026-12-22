module

public import XXZ.PassLower
public import XXZ.ReachContinuous
public import XXZ.Conditional

/-!
# Transferring the source estimate to all zero-source boxes before taking the dc limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

theorem source_lower (ht : 0 < t) (ha : Agree t K μ) (hw : Minimizes t K μ ω)
    {q : ℕ → ProbeBox t K μ} (hm : Matches q ω)
    (hl : ∀ᶠ i in atTop, ∀ ν : ℝ, 0 < ν →
      b ≤ 2*t*G (q i).state - 2*((q i).lines false).response ν)
    {k : Bool} (ho : Optical t K μ k D) : b ≤ D := by
  obtain ⟨f,hf,hd⟩ := ho
  choose φ hg using exists_ground t K μ
  have hx := ((pure_exhausts (L:=id) ht tendsto_id hg).matches ha hw).neutral
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with ν hn
  obtain ⟨P,hp⟩ := hm.response_exists hn false
  have hp' : ResponseAt t K μ ω ν P := hp
  have he := tendsto_nhds_unique (BoxResponse.tendsto (hf ν hn) hg)
    (hp'.limit (N:=id) ht hn tendsto_id hg hx k)
  rw [he]
  exact ge_of_tendsto ((hm.axis.const_mul (2*t)).sub ((hp q hm).const_mul 2))
    (hl.mono fun _ hi => hi ν hn)

theorem Starts.optical (hf : Starts D δ C (t,K,μ)) (hs : Side (t,K,μ))
    (hd : 0 < δ) (hc : 0 ≤ C) (ha : Agree t K μ) :
    ∀ k, Optical t K μ k (drude t K μ k) ∧ 0 < drude t K μ k := by
  obtain ⟨ω,hω⟩ := maximal_exists (t,K,μ)
  have ht : 0 < t := hs.1.pos
  obtain ⟨s,w,hw,he⟩ := hf.series hs hd hω
  obtain ⟨b,hb,hf⟩ := Pass.finite ht hs.1.bound μ hd hc
  choose e _ hg using fun i => (he i).1.pure
  let q : ℕ → ProbeBox t K μ := fun i =>
    ⟨(s.p i).L,(s.p i).h,e i,(s.p i).v,hg i,(s.p i).uniform,
      ⟨(s.p i).field.le,(he i).1.bound⟩⟩
  have hm : Matches q ω :=
    ⟨⟨s.grows,squeeze_zero (fun i => (s.p i).field.le) (fun i => (s.p i).bound) s.small⟩,
      fun w _ => tendsto_pi_nhds.mp s.tends w⟩
  have hl : ∀ᶠ i in atTop, ∀ ν : ℝ, 0 < ν →
      b ≤ 2*t*G (q i).state - 2*((q i).lines false).response ν := by
    filter_upwards [hw.eventually hf] with i hi
    exact hi (s.p i).field (he i).1.bound (hg i) (he i).1.floor
      (he i).1.length (he i).2 (s.p i).modulus_eq (s.p i).uniform
  obtain ⟨d,ho,_⟩ := ha.optical ht hω.1
  intro k
  rw [(ho k).drude_eq]
  exact ⟨ho k,hb.trans_le (source_lower ht ha hω.1 hm hl (ho k))⟩

theorem domain_optical (hp : p ∈ domain) (k : Bool) :
    Optical p.1 p.2.1 p.2.2 k (drude p.1 p.2.1 p.2.2 k) ∧ 0 < drude p.1 p.2.1 p.2.2 k := by
  obtain ⟨D,δ,C,_,hd,_,hc,hf⟩ := (domain_at hp).2.2
  exact hf.optical (side_plane hp.1) hd (zero_le_one.trans hc) (plane_agreement hp.1.1 hp.1.2 _) k

end XY.Square.Reach
