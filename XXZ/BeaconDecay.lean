module

public import XXZ.BeaconLog

/-!
# Stretched logarithmic decay throughout the ordered easy plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

theorem decay (hp : (t,K,μ) ∈ Drive.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t K μ ω → transverse ω = M t K μ →
      (∀ x, ‖spatialW ω x‖ ≤ C * logEnvelope (1/100000) ‖x‖) ∧
      (∃ F, Euclidean t K μ ω F) ∧
      ∀ F, Euclidean t K μ ω F → ∀ s, 0 ≤ s →
        ‖temporalW F s‖ ≤ C * logEnvelope (1/100000) s := by
  obtain ⟨ω,hω,he,-⟩ := M_attained t K μ
  have hz : Zone t K := Drive.zone_of hp.1
  obtain ⟨n,hn⟩ := eventually_atTop.mp (((spatial hp hω.1 he).and
    (temporal hp hω.1 he)).and (eventually_ge_atTop 2))
  have h₂ := (hn n le_rfl).2
  have hu : 0 < rate n := down_pos _
  let C := XY.Square.Near.price t K μ (106/M t K μ)
  have hc : 0 < C := by
    have hm : 0 < M t K μ := hp.2
    have h₁ := XY.Square.Near.positive t K μ
    unfold C XY.Square.Near.price
    positivity
  refine ⟨C+4/rate n,by positivity,?_⟩
  intro η hη hm
  have hw : η = ω := Upper.maximizer_unique hz.pos hz.bound
    (show η ∈ Upper.top t K μ from ⟨hη,hm⟩) ⟨hω.1,he⟩
  subst η
  refine ⟨?_,XY.Square.Near.table hz hη hm,?_⟩
  · intro x
    apply dominate h₂ (norm_nonneg _) hc.le
    · exact Decay.four (hη.1.1.bound _) (hη.1.1.bound _) (hη.1.1.bound _) (hη.1.1.bound _)
    exact fun k hk => (hn k hk).1.1 x
  intro F hF s hs
  apply dominate h₂ hs hc.le
  · exact Decay.four (hF.2 _ _ s hs).1 (hF.2 _ _ s hs).1 (hF.2 _ _ s hs).1 (hF.2 _ _ s hs).1
  exact fun k hk => (hn k hk).1.2 F hF s

end XY.Square.Beacon
