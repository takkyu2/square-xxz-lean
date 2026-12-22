module

public import XXZ.DockRate

/-!
# The remaining coarse event is a failure of capture or of a dominant label
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dock

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

def escape (M : Board L N) (i : M.r.Blocks) (u : Story L N) :=
  ¬(Shines M.m M.e M.G i u ∧ Captured M.r u i (M.G u i))

theorem outer (h : enough M c C) (hc : 0 < c) (hC : 0 ≤ C) (hf : frequent M c)
    (hr : Rare M.weight M.norm (demand C) (escape M)) : Port.calm M C := by
  apply pad M.hw M.hz (toll_nn hC)
  apply pad M.hw M.hz (pad_nonneg (toll_nn hC))
  have he := hr.either (compressed h hc hf) M.hw M.hz (demand_nn hC)
  refine he.restrict M.hw M.hz (by unfold demand pairRate; linarith) ?_
  intro i u hi
  rcases mem_union.mp hi with hh | hh
  · left
    intro hv
    rcases mem_union.mp hh with hh|hh
    · exact (mem_filter.mp hh).2 ⟨hv.2,hv.1.onward⟩
    exact (mem_filter.mp hh).2 hv.1.minor
  exact .inr hh

end XY.Square.Dock
