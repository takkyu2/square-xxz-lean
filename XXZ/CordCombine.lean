module

public import XXZ.CordLocal

/-!
# Combining the disjoint local prescriptions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

variable [NeZero z] [NeZero H] {b : p.Blocks}
  {F : p.Blocks → Finset (Crew.Ticket L N)} {c : ℝ}

theorem combine (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B) (hD : 0 < D) (hs : Dawn.free p S)
    (hv : A ⊆ choices h M c u P S w) (ht : ∀ j ∈ A, Local h j w G D (F j)) :
    Stage M h u S A w F ∧ Crew.Bundle u A G D F := by
  have ha : A ⊆ S := fun _ hi => (mem_filter.mp (hv hi)).1
  have hx : Dawn.free p A := fun i hi j hj => hs i (ha hi) j (ha hj)
  have he (j) (hj : j ∈ A) (i m) (hg : gate h j w i m) : u i ≠ some m := by
    obtain ⟨d⟩ := (mem_filter.mp (hv hj)).2.2
    exact blank hp hb d hg
  refine ⟨⟨hs,ha,he,fun j hj => (ht j hj).covers,
    fun j hj => (ht j hj).one.exists⟩,⟨local_apart hx ht,?_,fun j hj => (ht j hj).bound,
       fun j hj => (ht j hj).ticks,fun j hj => (ht j hj).one,local_disjoint hD hx ht⟩⟩
  intro a ha i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp ha
  exact he j hj _ _ ((ht j hj).covers _ h i hi)

end XY.Square.Cord
