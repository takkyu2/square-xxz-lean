module

public import XXZ.KnotEdge

/-!
# Unaffected transitions and validity of the global history
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Knot

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Spool

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {B H z : ℕ} [NeZero H] {h : p.t.width=z*H} {w : Fin z}
  {j k : p.Blocks} {A : Finset p.Blocks} {e : Edge L} {x y : Site L}
  {r l : ℕ} {φ ψ : Film L N}

theorem Patch.either (d : Patch B h A w u v) (ha : ¬acts B h A w i x)
    (he : v i=some (e,true)) (hx : Walls.incident e x) (hy : Walls.incident e y) :
    ¬acts B h A w i y := by
  rintro ⟨j,hj,r,hr,rfl,hh⟩
  have hv := d.dst j hj r hr _ he ⟨_,hh,hy⟩
  exact ha ⟨_,hj,r,hr,rfl,incident_in hv hx⟩

theorem both {C : Paint p} (ha : ¬acts B h A w i x) :
    φ i x=paste B h A w φ C i x ∧ φ (i+1) x=paste B h A w φ C (i+1) x :=
  ⟨(pastes (fun ht => ha (before ht))).symm,(pastes (fun ht => ha (after ht))).symm⟩

theorem Patch.valid (d : Patch B h A w u v) {C : Paint p} (hc : Fits B h A w φ v C)
    (hv : Crown.Valid (Region.turns u) φ) :
    Crown.Valid (Region.turns v) (paste B h A w φ C) := by
  intro i
  apply Reel.of_site
  intro x
  by_cases ha : acts B h A w i x
  · exact d.inside hc ha
  exact Reel.send (at_site (a:=u i) (hv i) x)
    (both ha).1 (both ha).2 (d.away i x ha) (fun _ he hx _ hy => both (d.either ha he hx hy))

end XY.Square.Knot
