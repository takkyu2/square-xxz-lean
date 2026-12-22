module

public import XXZ.CordSmaller

/-!
# Exact detection of the added joining bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

def joins (M : Board L N) (I : Finset M.p.Blocks) (u : Story L N)
    (R : Mark L N → Mark L N → Prop) (T : Finset (Brook.Loop u)) (i : Fin N) (e : Edge L) :=
  (∃ x y, R x (i,y) ∧ Walls.incident e y ∧ loopAt u x ∈ T) ∧
  ∃ x y, R x (i,y) ∧ Walls.incident e y ∧ ∃ j ∈ I, atMark u x = M.owner u j

theorem detect (h : Trace M u v R) (hm : 100*M.e < M.m)
    (hh : Sail.Room M u T I) (ht : marked u v R T T')
    (he : ∀ i e, link v i e → ¬link u i e → joins M I u R T i e)
    (i : Fin N) (e : Edge L) :
    clue M I v T' i e ↔ link v i e ∧ ¬link u i e := by
  have hn (r f) (hv : link v r f) (hu : ¬link u r f) : touches v T' r f := by
    obtain ⟨x,y,hx,hy,hl⟩ := (he r f hv hu).1
    have ha := (ht _ _ hx).mpr hl
    rcases hy with rfl|rfl
    · exact .inl ha
    exact .inr ha
  refine ⟨fun h' => ⟨h'.1,fun hi => original h ht hn hh hi h'⟩,?_⟩
  rintro ⟨hv,hu⟩
  refine ⟨hv,hn i e hv hu,?_⟩
  obtain ⟨x,y,hx,hy,j,hj,hs⟩ := (he i e hv hu).2
  have ha := bigger h ht hm hh hj hx hs
  rcases hy with rfl|rfl
  · exact .inl ha
  exact .inr ha

end XY.Square.Cord
