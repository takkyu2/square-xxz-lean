module

public import XXZ.WickMade

/-!
# A uniform microscopic prescription for the linear width estimate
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

theorem plans [NeZero B] (hg : Loft.limit B ≤ G) : Cord.plans B G := by
  intro L N _ M D _ k p hp j t u T I w A ha hd
  obtain ⟨F,⟨pack⟩⟩ := setup k hp hg ha hd
  exact ⟨F,fun _ hj => pack.terms hj,fun _ hf => pack.done hf t rfl⟩

theorem recover : Moor.recover := by
  apply Cord.recover
  intro B _ _
  exact ⟨Loft.limit B+1,inferInstance,plans (Nat.le_succ _)⟩

theorem offers {e m : ℝ} (he : 0 < e) (hu : e ≤ 1) (hm : 100*e < m) :
    Hull.offers m e := Moor.offers recover he hu hm

end XY.Square.Spool
