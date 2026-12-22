module

public import XXZ.PivotStart

/-!
# An initial bound valid for nearby couplings on all large tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

theorem start (hp : p ∈ Drive.regular) (he : 0 < ε) (d : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ q in 𝓝 p, q ∈ Drive.qualified → ∀ᶠ L in atTop,
      ∀ ψ, Ground q.1 q.2.1 q.2.2 L ψ → Holds p ψ k d ε := by
  obtain ⟨ω,hω,hm,-⟩ := M_attained p.1 p.2.1 p.2.2
  have ht : Tendsto (fun k => 144*(d:ℝ)*tail k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tail_limit.const_mul (144*(d:ℝ))
  filter_upwards [initial_phase hp hω.1 hm d,ht.eventually (gt_mem_nhds (half_pos he))] with k hk h
  let a := (magnetization p - ε/2 + 32*d*tail k)/2
  have hh (i) (hi : i ∈ range d) : a < measureAt p.1 p.2.1 p.2.2 ω (gauge k i) := by
    unfold a magnetization
    linarith only [hk i (mem_range.mp hi),h]
  filter_upwards [(eventually_all_finset (range d)).mpr fun i hi =>
    neutral_transfer hp hω.1 (gauge_grade k i) (hh i hi)] with q hq he'
  filter_upwards [(eventually_all_finset (range d)).mpr fun i hi => hq i hi he'] with L hL ψ hg
  intro i hi
  rw [gauge_value]
  have ha := hL i (mem_range.mpr hi) ψ hg
  unfold a at ha
  linarith only [ha]

end XY.Square.Pivot
