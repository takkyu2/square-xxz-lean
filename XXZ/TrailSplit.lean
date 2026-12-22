module

public import XXZ.TrailComp

/-!
# Disjointness of maximal connected pieces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type}
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

theorem sweep (hg : RouteSym g) (hc : ClosedIn g S A) (i : I) (l : List J)
    (hs : visited g i l ⊆ S) {x : I} (hx : x ∈ visited g i l) :
    i ∈ A ↔ x ∈ A := by
  induction l generalizing i with
  | nil => rw [mem_singleton.mp hx]
  | cons d l ih =>
    rw [visited] at hs hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Iff.rfl
    obtain ⟨hi,hh⟩ := insert_subset_iff.mp hs
    refine Iff.trans ⟨fun h => hc i h d (hh (start ..)),?_⟩ (ih _ hh hx)
    intro h
    obtain ⟨e,he⟩ := hg i d
    simpa only [he] using hc _ h e (he.symm ▸ hi)

theorem Piece.subset (h : Piece g S A) (hg : RouteSym g) (hb : Piece g S B)
    (hi : i ∈ A) (hj : i ∈ B) : A ⊆ B := by
  obtain ⟨hs,⟨x,l,rfl,_⟩,_⟩ := h
  intro y hy
  have hx := (sweep hg hb.2.2 x l hs hi).mpr hj
  exact (sweep hg hb.2.2 x l hs hy).mp hx

theorem Piece.unique (h : Piece g S A) (hg : RouteSym g) (hb : Piece g S B)
    (hi : i ∈ A) (hj : i ∈ B) : A = B :=
  Subset.antisymm (h.subset hg hb hi hj) (hb.subset hg h hj hi)

end XY.Square.Tracks
