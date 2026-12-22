module

public import XXZ.TileTransfer

/-!
# A double geometric grid with summable binary witness entropy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

def pace (j : ℕ) := 2^(j/2)
def fan (j : ℕ) := 2^(64*pace j)

def power : ℕ → ℕ
  | 0 => 0
  | j+1 => power j + 64*pace j

def bills : ℕ → ℕ
  | 0 => 0
  | j+1 => 256*pace j + 2*bills j

theorem pace_pos (j : ℕ) : 0 < pace j := by unfold pace; positivity

theorem pace_next (j : ℕ) : pace (j+2) = 2*pace j := by
  rw [pace,show (j+2)/2 = j/2+1 by omega,pow_succ',pace]

theorem pace_le (j : ℕ) : pace (j+1) ≤ 2*pace j := by
  rw [← pace_next]
  exact Nat.pow_le_pow_right (by decide) (by omega : (j+1)/2 ≤ (j+2)/2)

theorem pace_lb (j : ℕ) : pace j ≤ pace (j+1) :=
  Nat.pow_le_pow_right (by decide) (by omega : j/2 ≤ (j+1)/2)

theorem wide : Wide fan := by
  intro j
  exact (show 5 ≤ 2^3 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by have := pace_pos j; omega : 3 ≤ 64*pace j))

theorem heights (j : ℕ) : units fan j = 2^power j := by
  induction j <;> simp_all [units,fan,power,pow_add]

theorem entropy (j : ℕ) : countRec fan j = 2^bills j := by
  induction j with
  | zero => simp [countRec,bills]
  | succ j ih =>
    rw [countRec,ih,fan,← pow_mul,← pow_mul,← pow_add,bills]
    congr 1
    omega

theorem bills_le (j : ℕ) : bills j + 512*pace j ≤ 512 * 2^j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih _ =>
    rw [bills,bills,pace_next,pow_add]
    have := pace_le j
    norm_num
    omega

theorem height_low (j : ℕ) : 128*pace j ≤ power j+128 := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih _ =>
    rw [power,power,pace_next]
    have := pace_lb j
    omega

theorem height_slope (j : ℕ) : 64*j ≤ power j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [power]; have := pace_pos j; omega

theorem cover (m : ℕ) :
    ∃ k, m ≤ power k ∧ 2*power k ≤ 3*m+128 ∧ k ≤ m := by
  have he : ∃ j, m ≤ power j := ⟨m, le_trans (by omega) (height_slope m)⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_,Nat.find_min' he (le_trans (by omega) (height_slope m))⟩
  generalize hx : Nat.find he = k
  cases k with
  | zero => simp [power]
  | succ j =>
    have hl : power j < m := Nat.lt_of_not_le (Nat.find_min he (show j < Nat.find he by omega))
    rw [power]
    have := height_low j
    omega

theorem route (j : ℕ) : walkCost fan j + 1 ≤ 2^(3*j + power j) := by
  induction j with
  | zero => simp [walkCost,power]
  | succ j ih =>
    have ha : 1 ≤ fan j := le_trans (by decide) (wide j)
    rw [walkCost, power,show 3*(j+1)+(power j+64*pace j)=3+64*pace j+(3*j+power j) by omega,
      pow_add,pow_add,← show fan j = 2^(64*pace j) by rfl]
    have he := Nat.mul_le_mul_left (2^3*fan j) ih
    apply le_trans _ he
    nlinarith [Nat.mul_le_mul_right (walkCost fan j + 1) ha]

end XY.Square.Tile
