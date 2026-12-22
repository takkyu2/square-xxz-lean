module

public import XXZ.RackOld

/-!
# Localization of all changes in the new projection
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

theorem read_old (hj : j ∈ A) :
    scan (part (Loft.area p j B) u (Reel.clock h j w)) (2*(G*D)) =
      [((pack.pass j hj).job.edge,true)] := by
  obtain ⟨t,ht,hc⟩ := pack.first hj
  have ht' : t < 2*(G*D) := by omega
  apply Reel.single t ht'
  · exact cuts.mpr ⟨hc ▸ (pack.pass j hj).job.active,
      meet (Loft.anchor pack.fits (pack.pass j hj).job)⟩
  intro l hl m hm
  exact clock_inj (pack.room hj) ht' hl (hc.symm.trans (pack.old hj hl hm).1)

include hf in
theorem write (hj : j ∈ A) (hr : r < 2*(G*D))
    (ha : part (Loft.area p j B) v (Reel.clock h j w) r = some m) :
    part (Loft.area p j B) u (Reel.clock h j w) r = some m ∨
      ∃ l : (pack.pass j hj).Ix, Reel.clock h j w r ∈ ((pack.pass j hj).entry l).2 ∧
        m = (pack.pass j hj).recAt l := by
  obtain ⟨he,hm⟩ := cuts.mp ha
  by_cases ht : u (Reel.clock h j w r) = v (Reel.clock h j w r)
  · exact .inl (cuts.mpr ⟨ht.trans he,hm⟩)
  obtain ⟨k,hk,l,hi,hl⟩ := pack.change hf ht
  have hh := (pack.pass k hk).covers pack.fits pack.size.wide ((pack.pass k hk).listed l) hi
  obtain rfl := Option.some.inj (he.symm.trans hl)
  obtain rfl := pack.identify hj hk (pack.close_edge hj hr hm) hh.2
  exact .inr ⟨l,hi,rfl⟩

end Batch

end XY.Square.Spool
