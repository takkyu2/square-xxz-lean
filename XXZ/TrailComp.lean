module

public import XXZ.TrailTour

/-!
# Maximal closed subsets reached by a traversal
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

theorem Tour.insert_step (h : Tour g i S) (hg : RouteSym g) (hx : x ∈ S) {d : J} (hy : g x d ∉ S) :
    Tour g i (insert (g x d) S) := by
  obtain ⟨l,rfl,he,hl⟩ := h
  obtain ⟨m,hm,hs,hu⟩ := detour hg i l hx d
  exact ⟨m,hm,hs.trans he,by rw [hu,card_insert_of_notMem hy]; omega⟩

def ClosedIn (g : I → J → I) (S A : Finset I) :=
  ∀ i ∈ A, ∀ d, g i d ∈ S → g i d ∈ A

def Animal (g : I → J → I) (A : Finset I) := ∃ i, Tour g i A

def Piece (g : I → J → I) (S A : Finset I) :=
  A ⊆ S ∧ Animal g A ∧ ClosedIn g S A

theorem piece (hg : RouteSym g) (hi : i ∈ S) : ∃ A, Piece g S A ∧ i ∈ A := by
  let D := S.powerset.filter (Tour g i)
  have hd : D.Nonempty := by
    refine ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),?_⟩⟩
    exact ⟨[],rfl,rfl,by simp⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image D Finset.card hd
  obtain ⟨hs,ht⟩ := mem_filter.mp hA
  have ha := mem_powerset.mp hs
  refine ⟨A,⟨ha,⟨i,ht⟩,?_⟩,ht.mem⟩
  intro x hx d hy
  by_contra hn
  have hm := hmax (insert (g x d) A)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy ha),ht.insert_step hg hx hn⟩)
  rw [card_insert_of_notMem hn] at hm
  omega

end XY.Square.Tracks
