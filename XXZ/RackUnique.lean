module

public import XXZ.KnotMate

/-!
# Uniqueness of the local slot governing a transition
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

theorem unique (hj : j ∈ A) (hk : k ∈ A) (hr : r < 2*(G*D)) (hl : l < 2*(G*D))
    (he : Reel.clock h j w r=Reel.clock h k w l)
    (hx : x ∈ Loft.area p j B) (hy : x ∈ Loft.area p k B) : j=k ∧ r=l := by
  have hh := pack.cell hj hr hx (.inl rfl)
  rw [he] at hh
  obtain rfl := pack.identify hj hk hh (pack.cell hk hl hy (.inl rfl))
  exact ⟨rfl,clock_inj (pack.room hj) hr hl he⟩

theorem active_at (hj : j ∈ A) {l : (pack.pass j hj).Ix}
    (hi : i ∈ ((pack.pass j hj).entry l).2)
    (hx : Walls.incident ((pack.pass j hj).recAt l).1 x) : acts B h A w i x := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  let d := pack.pass j hj
  exact ⟨_,hj,_,(d.relative_bounds (fun _ => a) l).2,d.relative_eq (pack.room hj) (fun _ => a) l,
    incident_in (d.internal l) hx⟩

end Batch

end XY.Square.Spool
