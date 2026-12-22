module

public import XXZ.AzimuthTests

/-!
# Low-energy currents in moving frames
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand
open SwapTail XY.Square.Tile

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

def Verified (p q : Parameters) (z L : ℕ) (r : ℝ) :=
  ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 c E L ψ →
    Tests ψ (Cloud.level p) r clockwork divisor z

theorem emit (hp : p ∈ Drive.regular) :
    ∀ᶠ z in atTop, ∀ q : Parameters, Zone q.1 q.2.1 → expense q ≤ expense p+1 →
      ∀ L ≥ extent z, Verified p q z L (setRate (Cloud.level p)) →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 h E L ψ →
        Light ψ q.1 q.2.1 q.2.2 h E z := by
  have ha : 0 < Cloud.level p := by have hm := hp.2; unfold Cloud.level; positivity
  obtain ⟨hr,hu,hb,hl⟩ := rate_good ha
  filter_upwards [large,adjusted hr hb (M:=clockwork) (J:=divisor) le_rfl le_rfl,
    control_eventual (expense p+1)] with z hz he hc
  intro q hw hq L hle hL
  have hq := hc q hw.pos hq
  unfold Verified at hL
  filter_upwards [hL,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with h hh h₁ h₂
  intro E ψ hg i hi y hy v hv hv'
  have hs : Tile.patch L (sideN z) ⊆ area L z :=
    image_mono (atSite L) (product_subset_product (range_mono hz.full.1) (range_mono hz.full.1))
  have hm := current_bound he (hq L h₁ h₂ hg) hg hw h₁ (hh E ψ hg) hle (hs hi) (hs hy) hv
  dsimp only at hm
  rw [mul_div_assoc] at hm
  exact hm.trans (hz.bound (hz.wire (J:=divisor) le_rfl) (by unfold fare stepsCost; positivity)
    (hz.pit hr hb hl L divisor) ((div_le_iff₀ hw.pos).mpr hv'))

theorem focused_light (hp : p ∈ Drive.regular) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ q, ∀ᶠ L in atTop,
      Radius.Frame p q (focus k) δ L → ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 h E L ψ → Light ψ q.1 q.2.1 q.2.2 h E (k+1) := by
  have ha : 0 < Cloud.level p := by have hm := hp.2; unfold Cloud.level; positivity
  obtain ⟨hr,hu,hb,hl⟩ := rate_good ha
  obtain ⟨δ,hδ,H⟩ := focused_tests hp hr hu clockwork divisor
  obtain ⟨b,hb',hb''⟩ := Metric.mem_nhds_iff.mp (expenses hp.1.1)
  refine ⟨min δ b,lt_min hδ hb',?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (emit hp),H] with k hz hs
  intro q
  filter_upwards [hs q,eventually_ge_atTop (extent (k+1))] with L hL hle hF
  exact hz q hF.zone (hb'' (Metric.mem_ball.mpr (hF.near.trans_le (min_le_right ..))))
    L hle (hL (hF.relax (min_le_left ..) (down_pos _) le_rfl))

end XY.Square.Azimuth
