module

public import XXZ.CordGate

/-!
# Locating the chosen cells by their new joining bonds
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

structure Stage (_M : Board L N) (h : p.t.width=z*H) (u : Story L N)
    (S A : Finset p.Blocks) (w : Fin z)
    (F : p.Blocks → Finset (Crew.Ticket L N)) : Prop where
  free : Dawn.free p S
  sub : A ⊆ S
  blank : ∀ j ∈ A, ∀ i m, gate h j w i m → u i ≠ some m
  covers : ∀ j ∈ A, ∀ a ∈ F j, ∀ i ∈ a.2, gate h j w i a.1
  joins : ∀ j ∈ A, ∃ a ∈ F j, a.1.2=false

theorem Stage.change (s : Stage M h u S A w F) (hf : Fill u (A.biUnion F) v)
    (hn : u i ≠ v i) :
    ∃ j ∈ A, ∃ m, v i = some m ∧ gate h j w i m := by
  obtain ⟨a,ha,hi,he⟩ := hf.only i hn
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp ha
  exact ⟨j,hj,_,he,s.covers j hj a hb i hi⟩

theorem Stage.new (s : Stage M h u S A w F) (hf : Fill u (A.biUnion F) v) (hb : b ∈ A) :
    ∃ i e, gate h b w i (e,false) ∧ link v i e ∧ ¬link u i e := by
  obtain ⟨⟨⟨e,c⟩,t⟩,ht,he⟩ := s.joins b hb
  change c=false at he
  subst c
  obtain ⟨i,⟨hi,hv⟩,_⟩ := hf.once _ (mem_biUnion.mpr ⟨_,hb,ht⟩)
  have hg := s.covers _ hb _ ht i hi
  exact ⟨i,e,hg,hv,s.blank b hb _ _ hg⟩

end XY.Square.Cord
