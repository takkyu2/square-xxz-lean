module

public import XXZ.WickTrace

/-!
# The joining letter tests the two prescribed original colors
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

include hf

theorem test (hj : j ∈ A) (hr : r < 2*(G*D))
    (ha : part (Loft.area p j B) v (Reel.clock h j w) r = some (e,false))
    (hv : Crown.Valid (Region.turns v) ψ) :
    let d := pack.pass j hj
    let c := frames (Loft.area p j B) (Reel.clock h j w) ψ
    c 0 d.job.moving=c r d.word.r ∧ c 0 d.job.fixed=c r d.word.s := by
  let d := pack.pass j hj
  let c := frames (Loft.area p j B) (Reel.clock h j w) ψ
  let Q (a b : Bool) := a=c r d.word.r ∧ b=c r d.word.s
  have hh := Reel.read (pack.new_closed hf hj) (clock_succ h j w) hv
    (Q:=Helm.observe d.word.r d.word.s Q) (by
      intro l hl f he
      rw [← pack.unique_join hf hj hr hl ha he]
      exact ⟨rfl,rfl⟩)
  rw [pack.read_new hf hj] at hh
  exact ((d.word.fits Q _ _).mp hh).2

end Batch

end XY.Square.Spool
