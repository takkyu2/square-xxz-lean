module

public import XXZ.ReelFilm

/-!
# Only one selected cell can operate near a record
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

theorem seen (hj : j ∈ A) : Moor.active p j u (pack.pass j hj).job.tick :=
  (pack.pass j hj).job.seen pack.fits (le_trans (by decide : 2 ≤ 64) pack.size.wide)

theorem room (hj : j ∈ A) : w.val+1 < z :=
  (pack.pass j hj).job.test.room (pack.pass j hj).job.inside (pack.seen hj)

theorem cell (hj : j ∈ A) (hr : r < 2*(G*D)) (hx : x ∈ Loft.area p j B)
    (hy : Spar.near x y) :
    Region.Close p j (zone p (Reel.clock h j w r) y) :=
  Loft.near_cell pack.fits pack.size.wide M.r.parity hx hy (clock_index (pack.room hj) hr)

theorem close_edge (hj : j ∈ A) (hr : r < 2*(G*D)) (he : Reel.meets (Loft.area p j B) e) :
    Region.Close p j (zone p (Reel.clock h j w r) e.1) := by
  obtain ⟨x,hx,he⟩ := he
  exact pack.cell hj hr hx (.inr ⟨e,he,.inl rfl⟩)

theorem identify (hj : j ∈ A) (hk : k ∈ A) {t : p.Blocks}
    (ha : Region.Close p j t) (hb : Region.Close p k t) : j=k :=
  by_contra fun hn => pack.free j hj k hk hn ⟨t,ha,hb⟩

end Batch

end XY.Square.Spool
