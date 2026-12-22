module

public import XXZ.CordUndo

/-!
# Local record prescriptions with nonintersecting supports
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

structure Local (h : p.t.width=z*H) (j : p.Blocks) (w : Fin z) (G D : ℕ)
    (J : Finset (Ticket L N)) : Prop where
  clean : Crew.apart J
  covers : ∀ a ∈ J, ∀ i ∈ a.2, gate h j w i a.1
  bound : J.card ≤ G
  ticks : ∀ a ∈ J, a.2.card = D
  one : ∃! a, a ∈ J ∧ a.1.2=false

def program (h : p.t.width=z*H) (M : Board L N) (G D : ℕ) :=
  ∀ (u : Story L N) (T : Finset (Brook.Loop u)) (I : Finset M.p.Blocks)
    (w : Fin z) (A : Finset p.Blocks), Dawn.free p A →
      (∀ j ∈ A, Nonempty (Moor.Job h M u j w (pool M u T I))) →
    ∃ F : p.Blocks → Finset (Ticket L N),
      (∀ j ∈ A, Local h j w G D (F j)) ∧
      ∀ v, Fill u (A.biUnion F) v → made M I u v T

theorem local_apart (hs : Dawn.free p A) (ht : ∀ j ∈ A, Local h j w G D (F j)) :
    Crew.apart (A.biUnion F) := by
  intro a ha b hb i hi hi' he
  obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨k,hk,hb⟩ := mem_biUnion.mp hb
  have h₁ := (ht j hj).covers _ ha i hi
  have h₂ := (ht k hk).covers _ hb i hi'
  rw [he] at h₁
  obtain rfl := unique hs hj hk h₁ h₂
  exact (ht _ hj).clean a ha b hb _ hi hi' he

theorem local_disjoint (hD : 0 < D) (hs : Dawn.free p A)
    (ht : ∀ j ∈ A, Local h j w G D (F j)) :
    (A : Set p.Blocks).PairwiseDisjoint F := by
  intro j hj k hk hn
  refine disjoint_left.mpr fun a ha hb => hn ?_
  obtain ⟨i,hi⟩ := card_pos.mp (hD.trans_eq ((ht j hj).ticks _ ha).symm)
  exact unique hs hj hk ((ht j hj).covers _ ha i hi) ((ht k hk).covers _ hb i hi)

end XY.Square.Cord
