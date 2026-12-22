module

public import XXZ.SpoolBatch

/-!
# Identifying each selected time in a filled schedule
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

namespace Batch
variable (pack : Batch B h M u A w P F) (hf : Fill u (A.biUnion F) v)
include pack hf

theorem change (hn : u i ≠ v i) :
    ∃ j, ∃ hj : j ∈ A, ∃ l : (pack.pass j hj).Ix,
      i ∈ ((pack.pass j hj).entry l).2 ∧ v i=some ((pack.pass j hj).recAt l) := by
  obtain ⟨a,ha,hi,he⟩ := hf.only i hn
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp ha
  rw [pack.entries j hj] at hb
  obtain ⟨l,_,rfl⟩ := mem_image.mp hb
  exact ⟨j,hj,l,hi,he⟩

end Batch

namespace Pass
variable (d : Pass B h M u j w P)

def realizes (v : Story L N) (ρ : d.Ix → Fin D) :=
  ∀ l i, i ∈ (d.entry l).2 ∧ v i=some (d.recAt l) ↔ i=d.time l (ρ l)

theorem pick (hf : Fill u (A.biUnion F) v)
    (hm : ∀ l, d.entry l ∈ A.biUnion F) : ∃ ρ, d.realizes v ρ := by
  have hx (l : d.Ix) : ∃ a, ∀ i, i ∈ (d.entry l).2 ∧ v i=some (d.recAt l) ↔
      i=d.time l a := by
    obtain ⟨i,⟨hi,he⟩,hu⟩ := hf.once _ (hm l)
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    refine ⟨a,fun i => ⟨hu i,?_⟩⟩
    rintro rfl
    exact ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,he⟩
  choose ρ hρ using hx
  exact ⟨ρ,hρ⟩

end Pass

end XY.Square.Spool
