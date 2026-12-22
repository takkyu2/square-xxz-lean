module

public import XXZ.WeaveCutoff

/-!
# Cost of relocating one insertion and of one short step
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

theorem jump_mult : 2*jumps z = 8*z^8 := by unfold jumps fineN; ring

theorem step_value (hz : 128 ≤ z) : stepsCost (multi z) z ≤ (2:ℝ)^(z^9) := by
  rw [stepsCost,multi,jump_mult,show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [← Nat.mul_assoc,pow_succ' z 8]
  exact Nat.mul_le_mul_right _ (by omega)

theorem price (hz : 128 ≤ z) (hc : (96/a)*(z:ℝ)^10 ≤ multi z) :
    fee a (localCost (multi z) z) (z^10) ≤ (2:ℝ)^(z^9) := by
  have hu : 1 ≤ z^8 := one_le_pow₀ (by omega)
  have h₁ : 1+z/32+z/32*(8*z^8) ≤ z^9 := by
    have h₂ := Nat.mul_le_mul_right (z^8) (show 1+z/32+z/32*8 ≤ z by omega)
    rw [← pow_succ' z 8,add_mul,add_mul,one_mul] at h₂
    rw [← Nat.mul_assoc]
    change _ ≤ z^9 at h₂
    have h₃ := Nat.le_mul_of_pos_right (z/32) hu
    omega
  have h₂ : 1 ≤ multi z := one_le_pow₀ (by norm_num)
  have h₃ : 1 ≤ localCost (multi z) z := one_le_pow₀ h₂
  have h₄ := one_le_mul_of_one_le_of_one_le h₂ h₃
  calc
    _ = 1 + (96/a)*(z:ℝ)^10*localCost (multi z) z := by rw [fee,Nat.cast_pow]; ring
    _ ≤ multi z*localCost (multi z) z + multi z*localCost (multi z) z :=
      add_le_add h₄ (mul_le_mul_of_nonneg_right hc (zero_le_one.trans h₃))
    _ ≤ _ := by
      rw [← two_mul,localCost,multi,jump_mult,← pow_mul,← pow_add,← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem ratio_bound (hJ : 1024 ≤ J) : ratio J z ≤ (2:ℝ)^(z^10/256) := by
  have hh := (Nat.mul_le_mul_right (z^10/J) hJ).trans (Nat.mul_div_le _ J)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem floor_test (J : ℕ) (hz : 0 < z) : ratio J z * clip z < 1 := by
  have hu := Nat.div_le_self (z^10) J
  rw [ratio,clip,down,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) (by have : 0 < z^10 := pow_pos hz _; omega)

theorem adjusted (hr : 0 < r) (ha : 2*r ≤ a) (hm : 3^16 ≤ M) (hj : 1024 ≤ J) :
    ∀ᶠ z in atTop, Adjusted a r (multi z) (clip z) M J z := by
  filter_upwards [squeeze (96/a) 10 (by decide : 0 < 32),eventually_ge_atTop 128,
    eventually_ge_atTop ((J*3)^16),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4/r^2))] with z hc hz he h
  have hu : 1 ≤ z := by omega
  refine ⟨by omega,hr,ha,hm,by omega,he.trans (le_self_pow₀ hu (by decide)),?_,
    price hz hc,(down_pos _),floor_test J hu⟩
  have hd := (div_le_iff₀' (by positivity : 0 < r^2)).mp h
  unfold spanN
  push_cast
  apply (mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (z:ℝ)^7)).trans
  rw [mul_assoc,← pow_succ',← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hu) (by decide)) (sq_nonneg _)

end XY.Square.Weave
