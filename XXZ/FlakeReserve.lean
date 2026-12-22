module

public import XXZ.FlakeMiss

/-!
# Absorbing the number of scales by half of the common rate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

variable {B : ℕ} {A b : ℝ}

theorem cut_exp (hn : a ≤ c / 2) (hs : s ≤ c / 2) (hz : 0 ≤ Z) :
    a * (Z * Real.exp (-c)) ≤ Z * Real.exp (-s) := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hz
  calc
    _ ≤ Real.exp (c / 2) * Real.exp (-c) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c/2)]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith

theorem reserve [NeZero B] (hb : 0 < b) (hz : 0 ≤ Z)
    (hu : A*(B:ℝ)^3 ≤ β*volume L)
    (ht : 0 < β) (hl : a ≤ β*rate b B / 2) :
    a * (Z * Real.exp (-(β*volume L*rate b B))) ≤
      Z * Real.exp (-(b/2*B*A)) := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos _
  have hv : 1 ≤ volume L := by
    rw [volume]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α:=Site L)).ne'
  refine cut_exp (hl.trans ?_) ?_ hz
  · have hr : 0 < rate b B := by unfold rate; positivity
    gcongr
    exact le_mul_of_one_le_right ht.le hv
  rw [rate,← mul_div_assoc]
  field_simp
  nlinarith

end XY.Square.Sleet
