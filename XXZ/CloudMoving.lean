module

public import XXZ.CloudReady
public import XXZ.DriveMoving

/-!
# A uniform panel theorem for all scales with a polarized trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cloud

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}

theorem moving (ho : p ∈ Drive.regular) (m : ℕ) (he : 0 < ε) (hε : ε ≤ 1) :
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ ε^2/100 → ∀ R ≥ R₀,
    s^(m+1)*(R+3:ℝ) < δ → (fee p+1)/pop (Site R) ≤ s^8 →
    ∀ q L, R ≤ L → Radius.Frame p q s δ L → Panel p q L R s ε ∧ fee q ≤ fee p + 1 := by
  obtain ⟨δ₁,h₁,g₁⟩ := Radius.testing (Drive.domain ho) m (show 0 < ε^2/200 by positivity)
  obtain ⟨δ₂,R₀,h₂,g₂⟩ := Drive.moving ho m he
  have hf : Continuous fee := by unfold fee magnitude; fun_prop
  obtain ⟨b,hb,hf'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=p)) 1 zero_lt_one
  let w := min (min δ₁ δ₂) b
  have h₃ : w ≤ δ₁ := le_trans (min_le_left ..) (min_le_left ..)
  have h₄ : w ≤ δ₂ := le_trans (min_le_left ..) (min_le_right ..)
  refine ⟨w,R₀,lt_min (lt_min h₁ h₂) hb,?_⟩
  intro s hs ha R hr hh hv q L hL hF
  have hs' : s ≤ 1 := by linarith only [ha,pow_le_one₀ he.le hε (n:=2)]
  have hu := g₁ q L s (R+2) ⟨hs,by unfold Radius.budget; push_cast; linarith only [hh,h₃],
    hF.relax h₃ hs le_rfl⟩
  have hw := g₂ q L s R hs hs' hr hL (hh.trans_le h₄) (hF.relax h₄ hs le_rfl)
  have hfq : fee q ≤ fee p + 1 := by
    have hi := hf' (hF.near.trans_le (min_le_right ..))
    rw [Real.dist_eq] at hi
    linarith only [(abs_lt.mp hi).2]
  refine ⟨⟨hL,hs,ha,he,hε,(div_le_div_of_nonneg_right hfq (pop_pos _).le).trans hv,?_,?_⟩,hfq⟩
  · rintro v hv hc _ ⟨y,hy,rfl⟩
    rw [norm_sub_rev]
    simpa only [zero_add] using (hu v hv hc 0 y hy).le
  intro v hv hc
  rw [Pin.Net.wide_value]
  exact (hw v hv hc).le

end XY.Square.Cloud
