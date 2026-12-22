module

public import XXZ.PinUpper
public import XXZ.NearMode
public import XXZ.WideComm

/-!
# A finite geometric polynomial and its first commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}

def geom (A : Op X) (c : ℝ) : ℕ → Op X
  | 0 => 1
  | n+1 => 1 + (c:ℂ) • (A * geom A c n)

def budget (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + 4 * |c| * budget c n

theorem budget_nn (c : ℝ) (n : ℕ) : 0 ≤ budget c n := by
  induction n with
  | zero => rw [budget]; norm_num
  | succ n ih => rw [budget]; positivity

theorem commute (A : Op X) (c : ℝ) (n : ℕ) : Commute A (geom A c n) := by
  induction n with
  | zero => rw [geom]; exact Commute.one_right _
  | succ n ih =>
    rw [geom]
    exact (Commute.one_right A).add_right (((Commute.refl A).mul_right ih).smul_right _)

theorem adj (A : Op X) (c : ℝ) (n : ℕ) : (geom A c n)ᴴ = geom Aᴴ c n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,geom,conjTranspose_add,conjTranspose_one,conjTranspose_smul,conjTranspose_mul,ih,
      (commute Aᴴ c n).eq,Complex.star_def,Complex.conj_ofReal]

theorem geom_norm (ha : ‖A‖ ≤ 1) (c : ℝ) (n : ℕ) : ‖geom A c n‖ ≤ budget c n := by
  induction n with
  | zero => simp [geom,budget]
  | succ n ih =>
    rw [geom,budget]
    apply (norm_add_le ..).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one]
    have he := (norm_mul_le A (geom A c n)).trans
      (mul_le_of_le_one_left (norm_nonneg _) ha)
    linarith only [mul_le_mul_of_nonneg_left (he.trans ih) (abs_nonneg c),
      mul_nonneg (abs_nonneg c) (budget_nn c n)]

theorem comm (ha : ‖A‖ ≤ 1) (B : Op X) (c : ℝ) (n : ℕ) :
    ‖adOp (geom A c n) B‖ ≤ budget c n * ‖adOp A B‖ := by
  induction n with
  | zero => simp [adOp,geom,budget]
  | succ n ih =>
    rw [geom,budget,linear_ad,show adOp 1 B = 0 by simp [adOp],zero_add,smul_ad,
      product_ad,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have h₁ := (norm_mul_le (adOp A B) _).trans
      (mul_le_mul_of_nonneg_left (geom_norm ha c n) (norm_nonneg _))
    have h₂ := (norm_mul_le A (adOp (geom A c n) B)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ha).trans ih)
    have h₃ := (norm_add_le ..).trans (add_le_add h₁ h₂)
    linarith only [mul_le_mul_of_nonneg_left h₃ (abs_nonneg c),norm_nonneg (adOp A B),
      mul_nonneg (mul_nonneg (abs_nonneg c) (budget_nn c n)) (norm_nonneg (adOp A B))]

end XY.Square.Tower
