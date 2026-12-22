module

public import XXZ.TileErrors

/-!
# Quantitative decay of a long bond tested against vectors of small total energy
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

theorem Level.root (hs : Level m l k) {z : ℕ} (hz : z ≤ m)
    (hl : 8+2*((l+1)*(d*2)) ≤ z) {R B G : ℝ} (ht : 0 < t)
    (hr : 0 ≤ R) (hr' : R ≤ 2^(58*m)) (hb : B ≤ 9*noise z)
    (hg : G ≤ t*((2:ℝ)^(60*m))⁻¹) :
    2*√((R+R) * (2*G/t)) + 2*√(B+B) ≤ ((m:ℝ)^d)⁻¹ := by
  have ht' : 2*G/t ≤ 2*((2:ℝ)^(60*m))⁻¹ := by
    rw [div_le_iff₀ ht]; linarith only [hg]
  have ha : (R+R) * (2*G/t) ≤ 4*noise z := by
    apply (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ R+R)).trans
    apply (mul_le_mul_of_nonneg_right (add_le_add hr' hr') (by positivity :
      0 ≤ 2*((2:ℝ)^(60*m))⁻¹)).trans
    rw [noise,← mul_assoc,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀
      (by positivity) (by positivity)]
    nlinarith only [show (2:ℝ)^(58*m)*2^z ≤ 2^(60*m) by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by have := hs.large; omega)]
  have hno : 0 < noise z := by unfold noise; positivity
  have hsq : (√(noise z))^2 = noise z := Real.sq_sqrt hno.le
  have h₀ : 0 ≤ √(noise z) := Real.sqrt_nonneg _
  have h₁ : √((R+R) * (2*G/t)) ≤ 2*√(noise z) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [ha,hsq]⟩
  have h₂ : √(B+B) ≤ 5*√(noise z) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hb,hsq,hno]⟩
  have hv : 16*√(noise z) ≤ ((m:ℝ)^d)⁻¹ := by
    have hn : 0 < m := by have := hs.budget; omega
    have hh : (16*√(noise z))^2 ≤ (((m:ℝ)^d)⁻¹)^2 := by
      rw [mul_pow,hsq,noise,inv_pow,← pow_mul,← div_eq_mul_inv,← one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have he : (m:ℝ) ≤ (2^2)^(l+1) := by norm_num; exact_mod_cast hs.top.le
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (sq_nonneg _)).trans
      rw [show (16:ℝ)^2=2^8 by norm_num,← pow_mul,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hl
    exact le_of_sq_le_sq hh (by positivity)
  linarith only [h₁,h₂,hv,h₀]

end XY.Square.Tile
