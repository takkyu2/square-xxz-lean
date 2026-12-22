module

public import XXZ.FerryInside

/-!
# Detecting actual opposite labels at every step near an active point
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

def interesting (M : Board L N) (W : Finset M.r.Blocks) (H : Finset M.p.Blocks)
    (f : M.p.Blocks → Bool) (u : Story L N) (z : Mark L N) :=
  M.inner W (loc M.p z) ∧ loc M.p z ∉ H ∧ loopAt u z ∈ M.selected W f u ∧
    M.φ u (atMark u z) ≠ f (loc M.p z)

theorem mark_near (h : M.layer W H f u) (hz : mark M W f u z ≠ 0)
    (hn : loc M.p z ∉ Dike.around M.p H)
    (he : loopAt u z = loopAt u z')
    (hx : Region.Close M.p (loc M.p z) (loc M.p z')) :
    mark M W f u z' = mark M W f u z ∧ interesting M W H f u z' := by
  obtain ⟨hi,hl,hs⟩ := active hz
  have hi' := neighbors_inside h hz hx
  have he' : f (loc M.p z) = f (loc M.p z') := by
    rw [h.2.2 _ hi,h.2.2 _ hi',owner_near h hz hn _ hx]
  refine ⟨?_,hi',fun hv => hn ((Dike.around_mem ..).mpr ⟨_,hv,hx⟩),he ▸ hl,?_⟩
  · simp only [mark,aligned,Cape.err,hi,hi',ite_true,he,he']
  rw [← same_record he,← (actual_color h hi hs).1,← he']
  exact hs

end XY.Square.Ferry
