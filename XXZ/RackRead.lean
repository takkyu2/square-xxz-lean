module

public import XXZ.RackClosed

/-!
# The complete new sequence in every selected cell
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

theorem read_new (hj : j ∈ A) :
    scan (part (Loft.area p j B) v (Reel.clock h j w)) (2*(G*D)) =
      ((pack.pass j hj).job.edge,true)::(pack.pass j hj).word.data := by
  let d := pack.pass j hj
  obtain ⟨ρ,hρ⟩ := d.pick hf (pack.mem hj)
  obtain ⟨t,ht,hc⟩ := pack.first hj
  have ht' : t < 2*(G*D) := by omega
  refine Reel.front (α:=d.relative ρ) ht' ?_ (d.increasing ρ) ?_ ?_ ?_
  · exact cuts.mpr ⟨hf.keeps _ _ (hc ▸ d.job.active),meet (Loft.anchor pack.fits d.job)⟩
  · intro l
    have hh := d.relative_bounds ρ l
    exact ⟨ht.trans_le hh.1,hh.2⟩
  · intro l
    apply cuts.mpr
    rw [d.relative_eq (pack.room hj)]
    exact ⟨((hρ l _).mpr rfl).2,meet (d.internal l)⟩
  intro r hr m hm
  rcases pack.write hf hj hr hm with ha|⟨l,hi,rfl⟩
  · exact .inl (clock_inj (pack.room hj) ht' hr (hc.symm.trans (pack.old hj hr ha).1))
  have he := (hρ l _).mp ⟨hi,(cuts.mp hm).1⟩
  rw [← d.relative_eq (pack.room hj)] at he
  exact .inr ⟨l,clock_inj (pack.room hj) (d.relative_bounds ρ l).2 hr he.symm⟩

end Batch

end XY.Square.Spool
