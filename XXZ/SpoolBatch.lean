module

public import XXZ.SpoolLocal

/-!
# Simultaneous schedules on a separated set of cells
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

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

structure Batch (B : ℕ) (h : p.t.width=z*(G*D)) (M : Board L N) (u : Story L N)
    (A : Finset p.Blocks) (w : Fin z) (P : Mark L N → Prop)
    (F : p.Blocks → Finset (Crew.Ticket L N)) where
  fits : Sleet.Fits p M.n B
  size : Moor.Size B M.e
  free : Dawn.free p A
  pass : ∀ j ∈ A, Pass B h M u j w P
  entries : ∀ j, ∀ hj : j ∈ A, F j = (pass j hj).list

theorem setup [NeZero B] (k : Bench M B G D) (hp : Sleet.Fits p M.n B)
    (hg : Loft.limit B ≤ G) (ha : Dawn.free p A)
    (ht : ∀ j ∈ A, Nonempty (Moor.Job h M u j w P)) :
    ∃ F, Nonempty (Batch B h M u A w P F) := by
  let d (j) (hj : j ∈ A) : Pass B h M u j w P :=
    Classical.choice (exists_pass hp k.size.wide k.long hg (Classical.choice (ht j hj)))
  refine ⟨fun j => if hj : j ∈ A then (d j hj).list else ∅,⟨⟨hp,k.size,ha,d,?_⟩⟩⟩
  intro j hj
  exact dite_eq_left hj

namespace Batch

variable (pack : Batch B h M u A w P F)

include pack in
theorem terms (hj : j ∈ A) : Cord.Local h j w G D (F j) := by
  rw [pack.entries j hj]
  exact (pack.pass j hj).done pack.fits pack.size.wide

theorem mem (hj : j ∈ A) (l : (pack.pass j hj).Ix) :
    (pack.pass j hj).entry l ∈ A.biUnion F :=
  mem_biUnion.mpr ⟨_,hj,(pack.entries j hj).symm ▸ (pack.pass j hj).listed l⟩

end Batch

end XY.Square.Spool
