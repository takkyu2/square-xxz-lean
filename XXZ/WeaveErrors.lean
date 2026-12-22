module

public import XXZ.WeaveRisk
public import XXZ.WeaveSizes

/-!
# Accounting for the extreme cells, both endpoints, and every short transposition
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

def bad (z : ℕ) := down (32*z^6)

theorem Large.range (h : Large z) : z^6 ≤ z^10 ∧ z^9 ≤ z^10 ∧ z ≤ z^6 :=
  ⟨Nat.pow_le_pow_right h.pos (by decide),Nat.pow_le_pow_right h.pos (by decide),
    le_self_pow₀ (show 1 ≤ z from h.pos) (by decide)⟩

theorem Large.miss (h : Large z) (hr : 0 < r) (ha : 2*r ≤ a) (hl : 2*r/a ≤ down 64) :
    miss a r z ≤ 4*bad z := by
  have hz := h.pos
  obtain ⟨h₁,h₂,h₃⟩ := h.range
  have hc : (spanN z:ℝ)*spanN z ≤ 2^z := by
    rw [spanN,← Nat.cast_mul,← pow_add]
    exact_mod_cast h.blocks
  have he : ((spanN z:ℝ)*spanN z)^2 * loss a r (z^6) ≤ bad z := by
    have hh := pow_le_pow_left₀ (by positivity) hc 2
    rw [← pow_mul] at hh
    exact pay hr ha hl (by positivity) (sq_nonneg _) hh (by omega)
  have hb : (sideN z:ℝ)*sideN z * (((spanN z*spanN z:ℝ)^(z^7))^2 * loss a r (z^10)) ≤ bad z := by
    rw [← mul_assoc]
    have hu : ((spanN z:ℝ)*spanN z)^(z^7) ≤ 2^(z^8) := by
      rw [show z^8 = z*z^7 by ring,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hc _
    have hw : z^8 ≤ z^10 := Nat.pow_le_pow_right hz (by decide)
    refine pay hr ha hl (by positivity) (by positivity) (n:=z^10+z^10+z^8*2) ?_ (by omega)
    rw [sideN,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
  have hj : riskBig a r (sideN z) (z^10) ≤ bad z :=
    big hr ha hl (by positivity) (Nat.mul_le_mul_left 32 h₁)
  unfold Weave.miss risk
  linarith only [he,hb,hj]

theorem Large.action (h : Large z) (hc : c ≤ (2:ℝ)^(12*z^10)) (_hc' : 0 ≤ c)
    (ht : t ≤ (2:ℝ)^(8*z^10)) (ht' : 0 ≤ t) :
    c*(t*(stepsCost (multi z) z*baseError z)) ≤ bad z := by
  have hs := h.range
  rw [← mul_assoc,← mul_assoc]
  refine spend (n:=12*z^10+8*z^10+z^9) ?_ (by omega)
  rw [pow_add,pow_add]
  have h₁ := step_value h.high
  have h₂ : 0 ≤ stepsCost (multi z) z := by unfold stepsCost; positivity
  gcongr

theorem Large.pit (h : Large z) (hr : 0 < r) (ha : 2*r ≤ a) (hl : 2*r/a ≤ down 64) (L J : ℕ) :
    pit a r (multi z) (clip z) (baseError z) J z (Weave.area L z).card (moves L z).card ≤ 6*bad z := by
  obtain ⟨hu,hv⟩ := h.area L
  have hf : fault (multi z) (clip z) (baseError z) z (Weave.area L z).card ≤ bad z := by
    apply h.action _ (by positivity) _ (sq_nonneg _)
    · rw [show 12*z^10 = 4*z^10*3 by ring,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hu _
    rw [clip,down,inv_inv,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (ratio J z)^2 ≤ (2:ℝ)^(8*z^10) := by
    rw [ratio,← pow_mul]
    have := Nat.div_le_self (z^10) J
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hw := h.action (hv.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
    he (sq_nonneg _)
  unfold Weave.pit
  linarith only [hf,hw,h.miss hr ha hl]

end XY.Square.Weave
