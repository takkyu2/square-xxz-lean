module

public import XXZ.TileScale

/-!
# Uniform over all depths, including access to prescribed endpoints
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

theorem binary (j : ℕ) : j+1 ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

theorem exponential {x : ℝ} (hx : (m:ℝ) ≤ x) : (2:ℝ)^m ≤ Real.exp x := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply le_trans (pow_le_pow_left₀ (by norm_num) he m)
  rw [← Real.exp_nat_mul, mul_one]
  exact Real.exp_le_exp.mpr hx

theorem loss_le (hc : (m:ℝ)+513 ≤ (8*δ)^2/24*n) (j : ℕ) :
    (↑(fan j*fan j : ℕ):ℝ) * loss δ n fan j ≤ ((2:ℝ)^m)⁻¹*((2:ℝ)^j)⁻¹ := by
  let a := 128*pace j + bills j
  have ha : a ≤ 512 * 2^j := le_trans (by unfold a; omega) (bills_le j)
  have hb : (↑(m+j+a):ℝ) ≤ (8*δ)^2/24*↑(n*2^j : ℕ) := by
    have hu : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast binary j
    have hv : (a:ℝ) ≤ 512*2^j := by exact_mod_cast ha
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 2^j by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j))
        (Nat.cast_nonneg (α:=ℝ) m),hu,hv]
  have hd : (↑(fan j*fan j : ℕ):ℝ) * (countRec fan j:ℝ) = 2^a := by
    rw [entropy,fan]
    push_cast
    rw [← pow_add,← pow_add, show 64*pace j +64*pace j + bills j = a by unfold a; omega]
  rw [loss,← mul_assoc,hd,neg_mul,Real.exp_neg,← mul_inv,← pow_add,← div_eq_mul_inv,
    ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul,mul_comm,← pow_add]
  exact exponential hb

theorem basic_loss (hc : (m:ℝ)+513 ≤ (8*δ)^2/24*n) :
    Real.exp (-((8*δ)^2/24)*n) ≤ ((2:ℝ)^m)⁻¹ := by
  rw [neg_mul,Real.exp_neg]
  exact inv_anti₀ (by positivity) (exponential (by linarith))

theorem risk_le (hc : (m:ℝ)+513 ≤ (8*δ)^2/24*n) (k : ℕ) :
    risk δ n fan k ≤ ((2:ℝ)^m)⁻¹*(3-2*((2:ℝ)^k)⁻¹) := by
  induction k with
  | zero => simpa [risk,loss,countRec,show (3:ℝ)-2=1 by norm_num] using basic_loss hc
  | succ j ih =>
    rw [risk,pow_succ]
    apply (add_le_add ih (loss_le hc j)).trans
    rw [mul_inv]
    exact le_of_eq (by ring)

theorem risk_small (hc : (m:ℝ)+513 ≤ (8*δ)^2/24*n) (k : ℕ) :
    risk δ n fan k ≤ 3*((2:ℝ)^m)⁻¹ := by
  apply (risk_le hc k).trans
  rw [mul_comm (3:ℝ)]
  gcongr
  exact sub_le_self _ (by positivity)

end XY.Square.Tile
