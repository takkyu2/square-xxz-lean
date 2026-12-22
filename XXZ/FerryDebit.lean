module

public import XXZ.FerryPass

/-!
# Two local exceptions and the amount assigned to a crossing
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def debit (δ a : ℝ) (Y X : Mark L N → Prop) (F : Mark L N → ℝ) (z : Mark L N) :=
  (if Y z then 2*δ else 0) + (if X z then 2*δ else 0) + 8/a*F z

variable {Y X : Mark L N → Prop} {F : Mark L N → ℝ}

omit [NeZero N] in
theorem debit_nn (hd : 0 ≤ δ) (ha : 0 < a) (hf : ∀ z, 0 ≤ F z) (z) :
    0 ≤ debit δ a Y X F z := by
  unfold debit
  have := hf z
  split_ifs <;> positivity

omit [NeZero N] in
theorem debit_paid (hd : 0 ≤ δ) (ha : 0 < a) (hf : ∀ z, 0 ≤ F z)
    (h : Y z ∨ X z) : 2*δ ≤ debit δ a Y X F z := by
  have hx : 0 ≤ 8/a*F z := by have := hf z; positivity
  unfold debit
  split_ifs <;> first | linarith | tauto

theorem debit_power {l : ℕ} (hd : 0 ≤ δ) (ha : 0 < a)
    (h : a*R ≤ value ho u z l F) :
    8*(R:ℝ) ≤ value ho u z l (debit δ a Y X F) := by
  calc
    _ = 8/a*(a*R) := by field_simp
    _ ≤ 8/a*value ho u z l F := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [value_sum,Finset.mul_sum,value_sum]
      refine sum_le_sum fun i _ => ?_
      rw [debit]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)

end XY.Square.Ferry
