module

public import XXZ.RackOrder

/-!
# Every added edge is internal to its own operating square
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

include hf

theorem new_closed (hj : j ∈ A) :
    enclosed (Loft.area p j B) v (Reel.clock h j w) (2*(G*D)) := by
  intro r hr
  apply closed_of
  intro m hm
  rcases pack.write hf hj hr hm with ha|⟨l,_,rfl⟩
  · obtain ⟨he,ht⟩ := cuts.mp ha
    exact pack.old_closed hj r hr m he ht
  exact (pack.pass j hj).internal l

theorem joining (hj : j ∈ A) (hr : r < 2*(G*D))
    (ha : part (Loft.area p j B) v (Reel.clock h j w) r = some (e,false)) :
    ∃ l : (pack.pass j hj).Ix, Reel.clock h j w r ∈ ((pack.pass j hj).entry l).2 ∧
        (e,false) = (pack.pass j hj).recAt l := by
  rcases pack.write hf hj hr ha with he|hh
  · have ht := (pack.old hj hr he).2
    simp at ht
  exact hh

end Batch

end XY.Square.Spool
