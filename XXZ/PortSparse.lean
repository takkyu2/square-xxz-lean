module

public import XXZ.PortShare

/-!
# Absorbing the linear price per defect by rarity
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

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

def frequent (M : Board L N) (c : ℝ) :=
  Rare M.weight M.norm (c*M.B) (fun i u => M.trouble u i)

theorem rarity (h : frequent M c) (W : Finset M.r.Blocks) (H : Finset M.p.Blocks)
    (f : M.p.Blocks → Bool) :
    Ridge.Limit M.weight M.norm (M.layer W H f) (fun _ => c*M.B*H.card) := by
  refine Ridge.plain ((event_mono M.hw ?_).trans (h H))
  intro u he i hi
  rw [he.2.1] at hi
  exact (mem_filter.mp hi).2.2

theorem reduced (hc : 0 ≤ C) (hw : volume L+1 ≤ W.card)
    (hp : 0 ≤ a) (hp' : a ≤ 1) (hp'' : a*(C+c) ≤ c/2) {b : ℝ} (u : Story L N) :
    field M (a*b) u - (2*C*W.card + -(c*M.B/2)*H.card) ≤
      a*(field M b u - M.fee W H C) + (1-a)*(c*M.B*H.card) := by
  have hW := Nat.cast_nonneg (α:=ℝ) W.card
  unfold field Board.fee Board.cost
  linear_combination (a*C)*hw + (2*C*W.card)*hp' + ((M.B:ℝ)*H.card)*hp''

end XY.Square.Port
