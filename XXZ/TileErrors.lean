module

public import XXZ.TilePrice

/-!
# Counting every possible short link, including the two boundary clouds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}
  {d l w R : ℕ} {C : ℝ}

def noise (l : ℕ) := ((2:ℝ)^l)⁻¹

theorem Level.spend (hs : Level m l k) {z : ℕ} (hx : z ≤ m) {A B : ℝ}
    (_ha : 0 ≤ A) (_hb : 0 ≤ B) (hp : 0 ≤ p)
    (ha' : A ≤ 2^(200*m)) (hb' : B ≤ 2^m) (hp' : p ≤ (2^(512*m))⁻¹) :
    A * (B * (stepCost (multiplier l) (hops l)*p)) ≤ noise z := by
  have hh : 0 ≤ stepCost (multiplier l) (hops l) := by unfold stepCost; positivity
  calc
    _ ≤ (2:ℝ)^(200*m)*(2^m*(2^m*(2^(512*m))⁻¹)) := by have := hs.coef; gcongr
    _ ≤ _ := by
      rw [noise,← mul_assoc,← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀
        (by positivity) (by positivity),one_mul,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by have := hs.large; omega)

theorem Level.mist (hs : Level m l k) {z : ℕ} (hx : z ≤ m) (hd : 0 < δ) (hu : δ⁻¹ ≤ 2^l)
    (hp : 0 ≤ p) (hp' : p ≤ (2^(512*m))⁻¹) (hc : (z:ℝ)+513 ≤ (8*δ)^2/24*↑(l^2:ℕ))
    (L : ℕ) :
    let q := risk δ (l^2) fan k
    mistakes (multiplier l) δ p (q+q) (Real.exp (-((8*δ)^2/24)*↑(l^2:ℕ))) (hops l) (l^2)
      (arcs (hops l) (patch L (region l k))).card ≤ 9*noise z := by
  have h₁ : (δ⁻¹)^2 ≤ 2^m := by
    apply (pow_le_pow_left₀ (by positivity) hu 2).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by have := hs.large; omega)
  have h₂ : ((l^2:ℕ):ℝ) ≤ 2^(200*m) := by
    have ha : l ≤ 2^l := (Nat.lt_pow_self (by decide)).le
    have he := Nat.pow_le_pow_left ha 2
    rw [← pow_mul] at he
    exact_mod_cast he.trans (Nat.pow_le_pow_right (by decide) (show l*2 ≤ 200*m by have := hs.large; omega))
  have hh := hs.spend hx (by positivity) (by positivity) hp h₂ h₁ hp'
  have hz := hs.spend hx (by positivity) (sq_nonneg _) hp (hs.arcs_le L) (hs.toll hd hu) hp'
  dsimp only [mistakes,noise]
  unfold noise at hh hz
  linarith only [hh,hz,risk_small hc k,basic_loss hc]

end XY.Square.Tile
