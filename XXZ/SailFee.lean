module

public import XXZ.SailMenu

/-!
# Exponential cost of all postimages of a fixed layer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sail

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {T : Finset (Brook.Loop u)} {I : Finset M.p.Blocks}

namespace Stock
variable {D : Stock M} {b x y : ℝ}

theorem payment (hc : Board.unit+1 ≤ C) :
    volume L + Board.unit*M.cost H ≤ M.fee W H C := by
  have he : 0 ≤ Board.unit := by unfold Board.unit; norm_num
  refine le_trans ?_ (mul_le_mul hc (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (M.cost_nn H) (by linarith))
  rw [add_mul,one_mul,add_comm (Board.unit*_)]
  unfold Board.cost
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.B) (Nat.cast_nonneg (α:=ℝ) H.card)]

theorem first_test (h : 2^30 ≤ M.B) (hl : M.legal W H f) (hc : Board.unit+1 ≤ C)
    (hr : D.Recovery y) (k : Bool) :
    M.testOn W H f C (fun u => y*M.d*∑ z, D.one W H f u k z) := by
  apply Ridge.shift.mpr
  refine (hr (M.layer W H f) (openSet M W H f k) (picked M W f k) (menu M W f) (fun _ hu => room_of_layer hu k)
    (fun _ _ _ _ h => menu_mem k h)).trans ?_
  have hi := mul_le_mul_of_nonneg_right (Port.inventory h hl) (Real.exp_pos (volume L)).le
  rw [Finset.sum_mul,mul_assoc,← Real.exp_add,add_comm (Board.unit*_)] at hi
  refine le_trans (sum_le_sum ?_) (hi.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (payment hc)) M.hz))
  intro v _
  rw [mul_assoc,← Real.exp_add,add_comm _ (volume L)]
  exact mul_le_mul_of_nonneg_left (menu_card ..) (M.hw _)

end Stock

end XY.Square.Sail
