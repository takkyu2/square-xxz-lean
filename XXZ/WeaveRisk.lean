module

public import XXZ.WeavePrices

/-!
# Exponential budgets for union bounds with polynomially many cells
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

theorem spend (h₁ : c ≤ (2:ℝ)^n) (h₂ : n+d ≤ m) :
    c*down m ≤ down d := by
  apply (mul_le_mul_of_nonneg_right h₁ (down_pos m).le).trans
  rw [down,down,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h₂

theorem loss_bound (hr : 0 < r) (ha : 2*r ≤ a) (hl : 2*r/a ≤ down 64) (hk : 0 < k) :
    loss a r k ≤ down (100*k) := by
  have hp : 0 < a := (mul_pos (by norm_num) hr).trans_le ha
  unfold loss
  apply le_trans (b:=(4:ℝ)*((down 64)^k)^2) (by have := down_pos 64; gcongr)
  rw [down,inv_pow,inv_pow,← pow_mul,← pow_mul]
  exact spend (n:=2) (by norm_num) (by omega)

theorem pay (hr : 0 < r) (ha : 2*r ≤ a) (hl : 2*r/a ≤ down 64) (hk : 0 < k)
    (hc : 0 ≤ c) (hu : c ≤ (2:ℝ)^n) (he : n+d ≤ 100*k) :
    c*loss a r k ≤ down d :=
  (mul_le_mul_of_nonneg_left (loss_bound hr ha hl hk) hc).trans (spend hu he)

theorem big (hr : 0 < r) (ha : 2*r ≤ a) (hl : 2*r/a ≤ down 64) (hk : 0 < k)
    (hd : d ≤ 32*k) : riskBig a r (2^k) k ≤ down d := by
  have hc : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Tile.binary k
  rw [riskBig,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_assoc]
  refine pay hr ha hl hk (by positivity) (n:=5*k) ?_ (by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by positivity : (0:ℝ) ≤ 2^k*2^k)) (by positivity : (0:ℝ) ≤ 2^k*2^k)).trans_eq
  simp only [← pow_add]
  congr 1
  omega

end XY.Square.Weave
