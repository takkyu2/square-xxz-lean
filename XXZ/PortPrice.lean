module

public import XXZ.PortDilute

/-!
# Scaled budgets proportional to the fine scale per exception
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

namespace Board
variable (M : Board L N) (H : Finset M.p.Blocks)

def discount := (2:ℝ)^30/M.B
def cost := 1+volume L+M.B*(H.card:ℝ)
def unit := (10:ℝ)^24

theorem discount_nn : 0 ≤ M.discount := by unfold discount; positivity

theorem discount_le (h : 2^30 ≤ M.B) : M.discount ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem amp_le : M.d ≤ M.discount*M.amp := by
  have hb : 0 < (M.B:ℝ) := by exact_mod_cast M.scene.pos
  apply le_of_mul_le_mul_right _ (show 0 < (M.B:ℝ)^2 by positivity)
  exact M.scene.shell.trans (by unfold discount amp; field_simp; norm_num)

theorem volume_nn (L : ℕ) : 0 ≤ volume L := by unfold volume; positivity

theorem cost_nn : 0 ≤ M.cost H := by
  have := volume_nn L
  unfold cost
  positivity

theorem bill_le (h : 2^30 ≤ M.B) : M.discount*M.bill H ≤ unit*M.cost H := by
  have hb : 0 < (M.B:ℝ) := by exact_mod_cast M.scene.pos
  have he : M.discount*(10^12*(M.B:ℝ)^2*(3*H.card)) = 3221225472000000000000*(M.B:ℝ)*H.card := by
    unfold discount; field_simp; ring
  have hv := volume_nn L
  have ha := mul_le_mul_of_nonneg_right (M.discount_le h)
    (by positivity : 0 ≤ 3*volume L+1)
  rw [bill,Bank.fee,mul_add,he]
  unfold unit cost
  linarith [mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) H.card)]

end Board

end XY.Square.Port
