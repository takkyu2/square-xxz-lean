module

public import XXZ.SailTests

/-!
# Recoverable tests imply the required layer estimate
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

def share (a x y : ℝ) := min 1 (min (x/8) (a*y/32))

theorem positive (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) : 0 < share a x y := by
  unfold share; positivity

theorem upper : share a x y ≤ 1 := min_le_left ..

theorem force (h : 2^30 ≤ M.B) (hc : Board.unit+1 ≤ C)
    (hp : D.Passage a) (hf : D.Frequent x C) (hr : D.Recovery y)
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) : Port.Supply M (share a x y) (C+432) := by
  intro W _ H f hl
  have hC := (by unfold Board.unit; norm_num : 0 ≤ Board.unit+1).trans hc
  have he := le_trans (min_le_right 1 (min (x/8) (a*y/32))) (min_le_left ..)
  have he' := le_trans (min_le_right 1 (min (x/8) (a*y/32))) (min_le_right ..)
  exact Ferry.force (D.wide.mono (D.hr.trans D.order)) D.fit D.pos D.hr ha
    (D.both_nn W H f) (fun _ hu => both_pass hp hu) (positive ha hx hy).le upper
    (by unfold share; linarith only [he]) (by unfold share; linarith only [he'])
    (defect_test hC hf) (both_test h hl hc hr)

end Stock

end XY.Square.Sail
