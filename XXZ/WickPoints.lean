module

public import XXZ.WickTest

/-!
# The two strands meet the prescribed sites of the joining edge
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
variable {φ ψ : Film L N} {i₀ : ℕ}
include pack

theorem targets (hj : j ∈ A) :
    (pack.pass j hj).job.moving ∈ Loft.area p j B ∧
    (pack.pass j hj).job.fixed ∈ Loft.area p j B := by
  let d := (pack.pass j hj).job
  have hx := Loft.origin pack.fits (Gale.loc_eq.mp d.home).2
  exact ⟨Loft.widen (Loft.pad M.r.parity hx d.nextTo) (Nat.zero_le _) (by omega),
    Loft.widen (Loft.origin pack.fits d.keeps) (Nat.zero_le _) (by omega)⟩

include hf in
theorem joins_at (hj : j ∈ A) (hr : r < 2*(G*D))
    (ha : part (Loft.area p j B) v (Reel.clock h j w) r = some (e,false)) :
    let d := pack.pass j hj
    let c := Reel.clock h j w
    relation B h A w u v (c 0,d.job.moving) (c r,d.word.r) ∧
    relation B h A w u v (c 0,d.job.fixed) (c r,d.word.s) ∧
    Helm.ends e d.word.r d.word.s := by
  let d := pack.pass j hj
  obtain ⟨l,_,hl⟩ := pack.joining hf hj hr ha
  have he := d.ends_of hl
  have hz : Helm.inside (Loft.area p j B) e := pack.new_closed hf hj r hr _ (cuts.mp ha).1 (cuts.mp ha).2
  obtain ⟨hx,hy⟩ := pack.targets hj
  refine ⟨?_,?_,he⟩
  · intro φ ψ _ hψ ht
    have hh := (pack.test hf hj hr ha hψ).1
    exact (ht _ _ ((pack.patch hf).start hj hx)).trans ((Reel.clipped hx).symm.trans
      (hh.trans (Reel.clipped (incident_in hz he.left))))
  intro φ ψ _ hψ ht
  have hh := (pack.test hf hj hr ha hψ).2
  exact (ht _ _ ((pack.patch hf).start hj hy)).trans ((Reel.clipped hy).symm.trans
    (hh.trans (Reel.clipped (incident_in hz he.right))))

end Batch

end XY.Square.Spool
