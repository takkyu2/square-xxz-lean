module

public import XXZ.TileRisk

/-!
# Eight powers of the logarithm control all covariance rows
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

def budget (j : ℕ) : ℝ := 2 - ((2:ℝ)^(j+1))⁻¹
def rate (C : ℝ) (l j : ℕ) := C/((l:ℝ)+power j)^8

theorem pace_pow (j : ℕ) : (2:ℝ)^j ≤ 2*(pace j:ℝ)^2 := by
  have he : 2^j ≤ 2*pace j^2 := by
    rw [pace,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem budget_ok (j : ℕ) : budget j ≤ 2 := sub_le_self _ (by positivity)

theorem budget_cost (hc : 0 ≤ C) (hl : 0 < l) (hn : 16*n*C ≤ (l:ℝ)^4) (j : ℕ) :
    budget j + ↑(n*2^j : ℕ)*rate C l j ≤ budget (j+1) := by
  have ha : (pace j:ℝ) ≤ l + (power j:ℝ) := by
    exact_mod_cast (show pace j ≤ l+power j by have := height_low j; omega)
  have hh : (l:ℝ) ≤ l + (power j:ℝ) := le_add_of_nonneg_right (by positivity)
  have hu : ↑(n*2^j : ℕ)*rate C l j * (2:ℝ)^j * 4 ≤ 1 := by
    rw [rate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_div_assoc,
      div_mul_eq_mul_div,div_mul_eq_mul_div, div_le_one (by positivity)]
    calc
      _ ≤ (n:ℝ)*(2*(pace j:ℝ)^2)*C*(2*(pace j:ℝ)^2)*4 := by have := pace_pow j; gcongr
      _ = 16*n*C*(pace j:ℝ)^4 := by ring
      _ ≤ ((l:ℝ) + power j)^4 * ((l:ℝ) + power j)^4 := by gcongr; exact hn.trans (by gcongr)
      _ = _ := by ring
  have hv : ↑(n*2^j : ℕ)*rate C l j ≤ ((2:ℝ)^j*4)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity),← mul_assoc]
    exact hu
  rw [budget,budget,pow_succ _ (j+1),pow_succ,mul_inv,mul_inv,mul_inv]
  rw [mul_inv] at hv
  linarith only [hv]

theorem budget_open (hc : 0 ≤ C) (hl : 0 < l) (hn : 16*n*C ≤ (l:ℝ)^4) :
    1 + (n:ℝ)*(C/(l:ℝ)^8) ≤ budget 0 := by
  have hh := budget_cost hc hl hn 0
  norm_num [budget,rate,power] at hh ⊢
  linarith

end XY.Square.Tile
