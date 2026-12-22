module

public import XXZ.TileCutoff

/-!
# Sublinear powers for the amplitude loss and the wire bound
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

theorem Level.expenses (hs : Level m l k) : 2*l ≤ m ∧
    (2+64*l*(2:ℕ))*(2*hops l) ≤ m ∧ (l+64*l*(2*hops l)+l)*2 ≤ m ∧
    4*hops l+1 ≤ 2^m := by
  have he := hs.gaps
  have ha := hs.large
  have hl := hs.high
  have hu : 32*hops l ≤ l*hops l := Nat.mul_le_mul_right _ hl
  have hm := binary m
  rw [show 1024*l*hops l = 1024*(l*hops l) by ring] at he
  rw [show (2+64*l*2)*(2*hops l) = 4*hops l+256*(l*hops l) by ring,
    show (l+64*l*(2*hops l)+l)*2 = 4*l+256*(l*hops l) by ring]
  omega

theorem Level.coef (hs : Level m l k) :
    stepCost (multiplier l) (hops l) ≤ (2:ℝ)^m := by
  rw [stepCost, multiplier,show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hs.expenses.2.1

theorem Level.toll (hs : Level m l k) (hd : 0 < δ) (hu : δ⁻¹ ≤ 2^l) :
    (SwapTail.price (multiplier l) δ (hops l))^2 ≤ (2:ℝ)^m := by
  unfold SwapTail.price multiplier
  apply le_trans (b:=((2:ℝ)^l*(2^(64*l))^(2*hops l)*2^l)^2) (by gcongr)
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hs.expenses.2.2.1

theorem Level.wire (hs : Level m l k) (hd : 0 < δ) (hu : δ⁻¹ ≤ 2^l) :
    wireCost (multiplier l) δ (hops l) (walkCost fan k+2) ≤ (2:ℝ)^(58*m) := by
  have he : (4*(hops l:ℝ)+1) ≤ 2^m := by exact_mod_cast hs.expenses.2.2.2
  have ha : ((walkCost fan k+2 : ℕ) : ℝ) ≤ 2^(52*m) := by exact_mod_cast hs.length
  have hp : 0 ≤ stepCost (multiplier l) (hops l) := by unfold stepCost; positivity
  rw [wireCost]
  apply le_trans (b:=(2:ℝ)^(52*m)*(2^m*2^m)*(2^m)^4)
  · exact mul_le_mul (mul_le_mul ha
      (mul_le_mul (hs.toll hd hu) hs.coef hp (by positivity)) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) he 4) (by positivity) (by positivity)
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  exact le_of_eq (by congr 1; omega)

theorem Level.arcs_le (hs : Level m l k) (L : ℕ) :
    ((arcs (hops l) (patch L (region l k))).card:ℝ) ≤ 2^(200*m) := by
  have hh := (patch_card L (region l k)).trans (Nat.mul_le_mul hs.disp.2 hs.disp.2)
  have hu : (arcs (hops l) (patch L (region l k))).card ≤ 2^(200*m) := by
    apply (card_filter_le ..).trans
    rw [card_product]
    apply (Nat.mul_le_mul hh hh).trans
    simp only [← pow_add]
    exact le_of_eq (by congr 1; omega)
  exact_mod_cast hu

end XY.Square.Tile
