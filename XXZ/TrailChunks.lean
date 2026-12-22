module

public import XXZ.TrailLong

/-!
# Connected pieces and the size of their disjoint union
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type} [Fintype I] [Fintype X]
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

def chunks (g : I → J → I) (S : Finset I) (m : ℕ) :=
  (long g m).filter (Piece g S)

theorem in_chunks : A ∈ chunks g S m ↔ Piece g S A ∧ m ≤ A.card := by
  simp only [chunks,long,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.2.1,h.2⟩,h.1⟩⟩

theorem separate (hg : RouteSym g) : Set.PairwiseDisjoint (↑(chunks g S m) : Set (Finset I)) id := by
  intro A ha B hb hne
  refine disjoint_left.mpr fun i hi hj => ?_
  exact hne ((in_chunks.mp ha).1.unique hg (in_chunks.mp hb).1 hi hj)

theorem chunks_cover (hg : RouteSym g) (S : Finset I) :
    (chunks g S 0).biUnion id = S := by
  ext i
  constructor
  · intro hi
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hi
    exact (in_chunks.mp ha).1.1 hx
  intro hi
  obtain ⟨A,hp,hx⟩ := piece hg hi
  exact mem_biUnion.mpr ⟨A,in_chunks.mpr ⟨hp,Nat.zero_le _⟩,hx⟩

def mass (f : Finset (Finset I)) : ℕ := ∑ A ∈ f, A.card

def footprint (f : Finset (Finset I)) := f.biUnion id

theorem chunk_card (hg : RouteSym g) {f : Finset (Finset I)} (hf : f ⊆ chunks g S m) :
    (footprint f).card = mass f := by
  unfold footprint mass
  apply card_biUnion
  intro A ha B hb hne
  exact separate hg (hf ha) (hf hb) hne

end XY.Square.Tracks
