module

public import XXZ.WeavePrices

/-!
# Counting paths and possible local transpositions in the observation window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}
variable {y₀ : Site L}
variable {K μ E δ η : ℝ}

structure Large (z : ℕ) : Prop where
  high : 128 ≤ z
  blocks : z^100 ≤ 2^z
  chain : 16*z^50 ≤ 2^z
  incident : 17*z^8 ≤ 2^z

theorem large : ∀ᶠ z in atTop, Large z := by
  filter_upwards [eventually_ge_atTop 128,Tile.absorb_nat 1 100,Tile.absorb_nat 16 50,
    Tile.absorb_nat 17 8] with z hz h₁ h₂ h₃
  exact ⟨hz,by rwa [one_mul] at h₁,h₂,h₃⟩

theorem Large.pos (h : Large z) : 0 < z := by have := h.high; omega

theorem Large.full (h : Large z) : sideN z ≤ extent z ∧ extent z ≤ 2^(2*z^10) := by
  have hz := h.pos
  rw [extent,fineN,spanN,← Nat.mul_assoc,← pow_add,sideN]
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  rw [two_mul,pow_add 2]
  exact Nat.mul_le_mul_right _
    (((Nat.pow_le_pow_right hz (by decide : 8+50 ≤ 100)).trans h.blocks).trans
      (Nat.pow_le_pow_right (by decide) (le_self_pow₀ (show 1 ≤ z from hz) (by decide : (10:ℕ) ≠ 0))))

theorem Large.area (h : Large z) (L : ℕ) :
    ((area L z).card:ℝ) ≤ 2^(4*z^10) ∧ ((moves L z).card:ℝ) ≤ 2^(8*z^10) := by
  have hu := (Tile.patch_card L (extent z)).trans (Nat.mul_le_mul h.full.2 h.full.2)
  rw [← pow_add,show 2*z^10+2*z^10=4*z^10 by omega] at hu
  have he : (moves L z).card ≤ 2^(8*z^10) := by
    apply (card_filter_le ..).trans
    rw [card_product]
    apply (Nat.mul_le_mul hu hu).trans
    rw [← pow_add,show 4*z^10+4*z^10=8*z^10 by omega]
  exact ⟨by exact_mod_cast hu,by exact_mod_cast he⟩

theorem Large.legs (h : Large z) : (legs z:ℝ) ≤ 2^(z^10+z) := by
  have hv : 0 < sideN z := by unfold sideN; positivity
  have hz : 0 < spanN z := pow_pos h.pos _
  have h₁ := Nat.le_mul_of_pos_right (sideN z) hz
  have h₂ := Nat.le_mul_of_pos_left (spanN z) hv
  have he : Weave.legs z ≤ 2^(z^10+z) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul_left (sideN z) h.chain)
    unfold Weave.legs length
    change _ ≤ sideN z*(16*spanN z)
    nlinarith only [h₁,h₂,hv]
  exact_mod_cast he

theorem Large.wire (h : Large z) (hJ : 1024 ≤ J) :
    fare (multi z) J z ≤ (2:ℝ)^(z^10+z^10/8) := by
  have hz := h.pos
  have hj : 4*jumps z+1 ≤ 2^z := by
    have hu : 1 ≤ z^8 := one_le_pow₀ hz
    have := h.incident
    unfold jumps fineN
    omega
  have hj' : 4*jumps z+1 ≤ (2:ℝ)^z := by exact_mod_cast hj
  have h₁ := step_value h.high
  have h₂ := ratio_bound (z:=z) hJ
  have h₃ := h.legs
  have h₄ : 0 ≤ stepsCost (multi z) z := by unfold stepsCost; positivity
  have h₅ := zero_le_one.trans (ratio_ge J z)
  unfold fare
  apply le_trans (b:=(2:ℝ)^(z^10+z)*((2^(z^10/256))^2*2^(z^9))*(2^z)^4) (by gcongr)
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have h₆ := Nat.mul_le_mul_right (z^9) h.high
  rw [← pow_succ',show 9+1=(10:ℕ) by decide] at h₆
  have h₇ := le_self_pow₀ (show 1 ≤ z from hz) (by decide : (9:ℕ) ≠ 0)
  omega

end XY.Square.Weave
