module

public import XXZ.RackStart

/-!
# The original projection contains precisely the isolated turn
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

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel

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

theorem old (hj : j ∈ A) (hr : r < 2*(G*D))
    (ha : part (Loft.area p j B) u (Reel.clock h j w) r = some m) :
    (pack.pass j hj).job.tick=Reel.clock h j w r ∧ m=((pack.pass j hj).job.edge,true) := by
  obtain ⟨he,hm⟩ := cuts.mp ha
  let d := (pack.pass j hj).job
  have ht := d.test.unique (mem_union_left _ d.inside)
    (clock_in (h:=h) (j:=j) (pack.room hj) hr) (pack.seen hj) ⟨m,he,pack.close_edge hj hr hm⟩
  exact ⟨ht,Option.some.inj (he.symm.trans ((congrArg u ht).symm.trans d.active))⟩

theorem first (hj : j ∈ A) :
    ∃ t, t < G*D ∧ (pack.pass j hj).job.tick=Reel.clock h j w t := by
  obtain ⟨l,_,hl⟩ := mem_image.mp (pack.pass j hj).job.inside
  exact ⟨l.val,l.isLt,hl.symm.trans (clock_first (pack.room hj) l).symm⟩

theorem old_closed (hj : j ∈ A) :
    enclosed (Loft.area p j B) u (Reel.clock h j w) (2*(G*D)) := by
  intro r hr
  apply closed_of
  intro m hm
  rw [(pack.old hj hr hm).2]
  exact Loft.anchor pack.fits (pack.pass j hj).job

end Batch

end XY.Square.Spool
