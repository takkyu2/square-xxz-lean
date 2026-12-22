module

public import XXZ.WickPoints

/-!
# Every new joining edge belongs to a selected operation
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

include hf in
theorem latest (hv : link v i e) (hu : ¬link u i e) :
    ∃ j ∈ A, ∃ r, r < 2*(G*D) ∧ Reel.clock h j w r=i ∧
      part (Loft.area p j B) v (Reel.clock h j w) r = some (e,false) := by
  have hn : u i ≠ v i := fun he => hu (he.trans hv)
  obtain ⟨j,hj,r,hr,he,hx⟩ := pack.affected hf hn (m:=(e,false)) hv (.inl rfl)
  exact ⟨j,hj,r,hr,he,cuts.mpr ⟨(congrArg v he).trans hv,_,hx,.inl rfl⟩⟩

end Batch

end XY.Square.Spool
