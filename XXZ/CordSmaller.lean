module

public import XXZ.CordFraction

/-!
# An old joining bond cannot pass the detection test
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

theorem smaller (h : Trace M u v R)
    (hn : ∀ i e, link v i e → ¬link u i e → touches v T' i e)
    (hh : Sail.Room M u T I) (hx : R x a)
    (he : ∀ j ∈ I, atMark u x ≠ M.owner u j) :
    ¬large M I v T' a := by
  rintro ⟨j,hj,hb⟩
  have hl : Facet.fraction (M.p.assignment u j) (atMark u x) ≤ M.e :=
    (Ice.share_control M.scene.fine u j (hh.clean _ hj)).2 _ (he j hj)
  refine not_le.mpr hb (le_trans ?_ (le_trans (add_le_add hl (h.small j)) (two_mul _).ge))
  exact share_or (fun i hi hg => (h.push hn hx (not_not.mp hg) hi).symm)

def clue (M : Board L N) (I : Finset M.p.Blocks) (v : Story L N)
    (T' : Finset (Brook.Loop v)) (i : Fin N) (e : Edge L) :=
  link v i e ∧ touches v T' i e ∧
    (large M I v T' (i,e.1) ∨ large M I v T' (i,tip e))

theorem original (h : Trace M u v R) (ht : marked u v R T T')
    (hn : ∀ i e, link v i e → ¬link u i e → touches v T' i e)
    (hh : Sail.Room M u T I) (hu : link u i e) :
    ¬clue M I v T' i e := by
  rintro ⟨_,hc,hb⟩
  have hl := links hu
  have ha (j) (hj : j ∈ I) : node u i e.1 ≠ M.owner u j := by
    rcases (h.old ht hu).mp hc with he|he
    · exact hh.apart _ he _ hj
    rw [hl];exact hh.apart _ he _ hj
  obtain ⟨hx,hy⟩ := h.fixed _ _ hu
  rcases hb with hb|hb
  · exact smaller h hn hh hx ha hb
  exact smaller h hn hh hy (fun j hj => fun hv => ha j hj (hl.trans hv)) hb

end XY.Square.Cord
