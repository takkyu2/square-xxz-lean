module

public import XXZ.RackUnique

/-!
# The prepared filling gives a simultaneous replacement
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

include hf

theorem affected (hn : u i ≠ v i) (hv : v i=some m)
    (hx : Walls.incident m.1 x) : acts B h A w i x := by
  obtain ⟨j,hj,l,hi,he⟩ := pack.change hf hn
  obtain rfl := Option.some.inj (hv.symm.trans he)
  exact pack.active_at hj hi hx

theorem patch : Knot.Patch B h A w u v where
  uniq := fun _ hj _ hk _ hr _ hl he _ hx hy => pack.unique hj hk hr hl he hx hy
  src := fun _ hj => pack.old_closed hj
  dst := fun _ hj => pack.new_closed hf hj
  same := fun _ hj => pack.balance hf hj
  away := by
    intro i x ha e hx
    refine ⟨hf.keeps i _,fun hv => ?_⟩
    by_cases hh : u i=v i
    · exact hh.trans hv
    exact (ha (pack.affected hf hh hv hx)).elim

end Batch

end XY.Square.Spool
