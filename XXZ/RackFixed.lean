module

public import XXZ.RackPatch

/-!
# Original joining bonds and the initial slice stay fixed
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Batch
variable (pack : Batch B h M u A w P F) (hf : Fill u (A.biUnion F) v)
variable {r l : ℕ}
include pack

theorem original (hu : link u i e) (hx : Walls.incident e x) :
    ¬Knot.interior B h A w i x := by
  rintro ⟨j,hj,r,_,hr,rfl,ha⟩
  have he : part (Loft.area p j B) u (Reel.clock h j w) r=some (e,false) :=
    cuts.mpr ⟨hu,x,ha,hx⟩
  have hh := (pack.old hj hr he).2
  simp at hh

theorem initial (x : Site L) :
    ¬Knot.interior B h A w 0 x := by
  rintro ⟨j,hj,r,hp,hr,he,_⟩
  exact clock_ne (pack.room hj) hr hp he

end Batch

end XY.Square.Spool
