module

public import XXZ.RippleSampling

/-!
# Positive optical Drude atom throughout the ordered easy plane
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

theorem positive (hp : (t,K,μ) ∈ Drive.regular) :
    drude t K μ false = drude t K μ true ∧ ∀ ω, Minimizes t K μ ω → ∀ k,
      (∀ D, Optical t K μ k D ↔ D = drude t K μ k) ∧
      0 < drude t K μ k ∧ drude t K μ k ≤ 2*t*XY.G ω := by
  obtain ⟨ω,hw,hm,-⟩ := M_attained t K μ
  obtain ⟨C,hC,hq⟩ := tail hp hw.1 hm
  have hz := Drive.agree_of hp.1
  have hk : |K| ≤ 2*t := (Drive.zone_of hp.1).bound
  have ht : 0 < t := hp.1.1
  have hm' := hp.2
  change 0 < M t K μ at hm'
  let δ := M t K μ/32
  have hd : 0 < δ := by unfold δ; positivity
  have ha : 16*δ ≤ (amplitude ω).re := by
    rw [transverse_eq hw.1.1.1] at hm
    unfold δ; linarith
  have hc : 0 < 2*C := by positivity
  obtain ⟨B,hB,a,hA,hf⟩ := Rill.finite ht hk μ hd hc.le
  obtain ⟨b,hb,h₀,hh⟩ := sampling ht hk hw.1 hm hd hc ha (by rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]) B
  have hu : ∀ᶠ i in atTop, ∀ ν : ℝ, 0 < ν →
      a ≤ 2*t*XY.G (b i).state - 2*(spectrum (b i) (heightN B i)).response ν := by
    filter_upwards [hf] with i hi
    obtain ⟨he,hr,h₁,h₂,h₃,h₄⟩ := hh i
    exact hi he (b i).range.2 (b i).ground h₁ h₂ h₃ h₄ hr (b i).uniform
  have hL : ∀ᶠ i in atTop, 2*heightN B i ≤ (b i).L :=
    Eventually.of_forall fun i => (hh i).2.2.2.2.1
  refine ⟨drude_axes ht K μ,fun η hη k => ?_⟩
  obtain ⟨D,hg,-,hle⟩ := hz.optical ht hη
  rw [(hg k).drude_eq]
  exact ⟨fun x => (hg k).iff_eq x |>.trans (by rw [(hg k).drude_eq]),
    hA.trans_le (lower ht hz hw.1 hb h₀ (height_limit hB) hL hu (hg k)),hle⟩

end XY.Square.Ripple
