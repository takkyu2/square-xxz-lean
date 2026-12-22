module

public import XXZ.MastLarge

/-!
# Combining the two uses of local recovery
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

theorem ready (h : Large (Stock.share a x y) c C M.d M.B M.R (M.j+M.k))
    (hC : Board.unit+1 ≤ C) (hc : 0 < c) (hf : Port.frequent M c) (hg : Mast.calm M c)
    (hp : D.Passage a) (hx : D.Frequent x C) (hr : D.Recovery y)
    (ha : 0 < a) (hu : 0 < x) (hv : 0 < y) :
    Dock.Ready M (Stock.share a x y) c (C+432) := by
  have hC' := (by unfold Board.unit; norm_num : 0 ≤ Board.unit+1).trans hC
  obtain ⟨he,hd,ht⟩ := reduce hc hC' h D.order
  refine ⟨h.size,he,hf,?_,Stock.force h.size hC hp hx hr ha hu hv⟩
  have hs := Dock.demand_nn (show 0 ≤ C+432 by positivity)
  refine Mast.escape hs (hg.restrict M.hw M.hz ht (fun _ _ h => h)) ?_ ?_
  · have hm := Dock.route_tower M.hw M.hz (E:=fun i u => M.trouble u i) (s:=c*M.B) hf
      (Shore.join M.s M.a) (by positivity) h.thin hd
    refine hm.restrict M.hw M.hz le_rfl ?_
    intro i u hi
    obtain ⟨j,hj,he⟩ := mem_image.mp hi
    exact ⟨j,(mem_filter.mp hj).2,he⟩
  refine Mast.rare hp hx hr ha hC' (Dock.pair_nonneg hs) (Stock.positive ha hu hv).le ?_ ?_ h.last
  · unfold Stock.share
    exact (min_le_of_right_le (min_le_of_left_le (by linarith)))
  unfold Stock.share
  exact (min_le_of_right_le (min_le_of_right_le (by nlinarith)))

end XY.Square.Mast
