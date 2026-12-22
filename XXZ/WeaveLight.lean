module

public import XXZ.WeaveTested

/-!
# The current between two sites has stretched logarithmic weight at low energies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile
open Pulse.Iso

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}
variable {y₀ : Site L}
variable {K μ E δ η : ℝ}

def allowance (z : ℕ) := down (z^10+z^10/2)

theorem Large.bound (h : Large z) (hf : c ≤ 2^(z^10+z^10/8)) (hf' : 0 ≤ c)
    (hg : t ≤ 6*bad z) (he : a ≤ allowance z) :
    2*√((c+c)*(2*a)) + 2*√(t+t) ≤ down (8*z^6) := by
  have hz := h.pos
  have hp : 1 ≤ z^6 := one_le_pow₀ (show 1 ≤ z from hz)
  have hh : 128*z^6 ≤ z^10 := by
    rw [show z^10 = z^4*z^6 by ring]
    exact Nat.mul_le_mul_right _ (h.high.trans (le_self_pow₀ (show 1 ≤ z from hz) (by decide)))
  have h₁ : (c+c)*(2*a) ≤ (down (8*z^6)/4)^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (add_nonneg hf' hf')).trans
    have hu : 0 < allowance z := down_pos _
    apply (mul_le_mul_of_nonneg_right (add_le_add hf hf) (by positivity : 0 ≤ 2*allowance z)).trans
    rw [← two_mul,div_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 4^2),
      mul_right_comm _ _ ((4:ℝ)^2),← mul_assoc,allowance,down,down,inv_pow,← pow_mul]
    exact spend (n:=6+(z^10+z^10/8)) (by rw [pow_add]; ring_nf; exact le_rfl) (by omega)
  have h₂ : t+t ≤ (down (8*z^6)/4)^2 := by
    rw [div_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 4^2),down,inv_pow,← pow_mul]
    apply le_trans (b:=192*bad z) (by linarith only [hg])
    exact spend (n:=8) (by norm_num) (by omega)
  have h₃ : 0 ≤ down (8*z^6)/4 := div_nonneg (down_pos _).le (by norm_num)
  linarith only [Real.sqrt_le_iff.mpr ⟨h₃,h₁⟩,Real.sqrt_le_iff.mpr ⟨h₃,h₂⟩]

def Light (ψ : Wave (Site L)) (t K μ h E : ℝ) (z : ℕ) :=
  ∀ j ∈ Tile.patch L (sideN z), ∀ y ∈ Tile.patch L (sideN z), ∀ v : Wave (Site L),
    mass v ≤ 1 → (ev v (gapOp t K μ h E L)).re ≤ allowance z*t →
      ‖br v (SwapTail.current j y *ᵥ ψ)‖ ≤ down (8*z^6)

theorem light (hp : p ∈ Drive.regular) :
    ∀ᶠ z in atTop, ∀ᶠ q in 𝓝 p, Zone q.1 q.2.1 → ∀ᶠ L in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 h E L ψ → Light ψ q.1 q.2.1 q.2.2 h E z := by
  have ha : 0 < Cloud.level p := by have hm := hp.2; unfold Cloud.level; positivity
  obtain ⟨hr,hu,hb,hl⟩ := rate_good ha
  filter_upwards [admissible hp.1.1 ha,tests hp hr hu clockwork divisor] with z hz hs
  obtain ⟨hz,he,hc⟩ := hz
  filter_upwards [hc,hs] with q hq ht hw
  filter_upwards [ht hw,eventually_ge_atTop (extent z)] with L hL hle
  filter_upwards [hL,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with h hh h₁ h₂
  intro E ψ hg i hi y hy v hv hv'
  have hs : Tile.patch L (sideN z) ⊆ area L z :=
    image_mono (atSite L) (product_subset_product (range_mono hz.full.1) (range_mono hz.full.1))
  have hm := current_bound he (hq hw.pos L h₁ h₂ hg) hg hw h₁ (hh E ψ hg) hle (hs hi) (hs hy) hv
  dsimp only at hm
  rw [mul_div_assoc] at hm
  exact hm.trans (hz.bound (hz.wire (J:=divisor) le_rfl) (by unfold fare stepsCost; positivity)
    (hz.pit hr hb hl L divisor) ((div_le_iff₀ hw.pos).mpr hv'))

end XY.Square.Weave
