module

public import XXZ.FerryLoad

/-!
# Absorbing the volume of fine exceptions at exactly the linear scale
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

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem rescale {P Q V b x y : ℝ} (h : V ≤ 108*(M.B:ℝ)^3*H.card+4*P+8/a*Q)
    (ha : 0 < a) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 8*b ≤ x) (hy : 16*b ≤ a*y) :
    2*(b*M.d*V) ≤ x*M.d*P + y*M.d*Q + 864*M.B*H.card := by
  have hd := M.scene.hd
  have hr := M.scene.shell
  have hh : b*M.d*M.B^2 ≤ 4 :=
    (by rw [mul_assoc]; exact (mul_le_of_le_one_left (by positivity) hb').trans hr)
  have hy' : 16*b/a ≤ y := (div_le_iff₀ ha).mpr (by rwa [mul_comm y])
  linear_combination 2*b*M.d*h + M.d*P*hx + M.d*Q*hy' + 216*M.B*H.card*hh

theorem slack {b : ℝ} (hc : C+432 ≤ b) :
    2*M.fee W H C + 864*M.B*H.card ≤ 2*M.fee W H b := by
  have hv := Board.volume_nn L
  have h' : 0 ≤ b-C-432 := by linarith
  unfold Board.fee
  have ht : (M.B:ℝ)*H.card ≤ M.cost H+W.card := by
    unfold Board.cost
    linarith [Nat.cast_nonneg (α:=ℝ) W.card]
  have hx := M.cost_nn H
  linear_combination 864*ht + 2*(M.cost H+W.card)*(neg_nonpos.mpr h')

end XY.Square.Ferry
