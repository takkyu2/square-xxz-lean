module

public import XXZ.RippleTail

/-!
# Selecting large boxes for the auxiliary fixed-width strip tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Selection Pulse.Iso Rill
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Expansion.Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}
variable {b : ℕ → ProbeBox t K μ} {ω : State} {W : ℕ → ℕ} {a : ℝ}

theorem sampling (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) (ha : 16*δ ≤ (amplitude ω).re)
    (hC : Reach.Tail (C/2) ω) (B : ℕ) :
    ∃ b : ℕ → ProbeBox t K μ, Matches b ω ∧
      Tendsto (fun i => (b i).state) atTop (𝓝 ω) ∧
      ∀ i, 0 < (b i).h ∧ modulus (b i).ψ = (b i).ψ ∧
        8*B ≤ (b i).L ∧ B*Cut.len (i+1) ≤ (b i).L ∧ 2*heightN B i ≤ (b i).L ∧
        Tile.Quiet (b i).ψ δ C (B*Cut.len (i+1)) := by
  obtain ⟨s,hs⟩ := source_series ht hk hw hm
  have hh (k : ℕ) : ∃ i, k ≤ i ∧ (s.p i).h ≤ 1 ∧ 8*B ≤ (s.p i).L ∧
      B*Cut.len (k+1) ≤ (s.p i).L ∧ 2*heightN B k ≤ (s.p i).L ∧
      Tile.Quiet (s.p i).v δ C (B*Cut.len (k+1)) := by
    have hq : ω ∈ Reach.gate (2*δ) (C/2) (B*Cut.len (k+1)) :=
      ⟨by linarith,fun j hj x hx _ => hC j hj x hx⟩
    apply Eventually.exists (f:=atTop)
    filter_upwards [eventually_ge_atTop k,s.small.eventually (ge_mem_nhds one_pos),
      s.grows.eventually (eventually_ge_atTop (8*B)),
      s.grows.eventually (eventually_ge_atTop (B*Cut.len (k+1))),
      s.grows.eventually (eventually_ge_atTop (2*heightN B k)),
      Reach.slack s.tends hq hd hc] with i h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,(s.p i).bound.trans h₂,h₃,h₄,h₅,Reach.patch_iff.mpr h₆⟩
  choose u hu h₁ h₂ h₃ h₄ h₅ using hh
  have hv : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  choose E _ hg using fun i => hs (u i)
  let b (i) : ProbeBox t K μ := ⟨_,_,_,_,hg i,(s.p (u i)).uniform,(s.p (u i)).field.le,h₁ i⟩
  have he : Exhausts b :=
    ⟨s.grows.comp hv,squeeze_zero (fun i => (s.p (u i)).field.le)
      (fun i => (s.p (u i)).bound) (s.small.comp hv)⟩
  have hl : Tendsto (fun i => (b i).state) atTop (𝓝 ω) := s.tends.comp hv
  exact ⟨b,⟨he,fun w _ => tendsto_pi_nhds.mp hl w⟩,hl,fun i =>
    ⟨(s.p (u i)).field,(s.p (u i)).modulus_eq,h₂ i,h₃ i,h₄ i,h₅ i⟩⟩

end XY.Square.Ripple
