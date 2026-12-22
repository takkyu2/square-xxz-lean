module

public import XXZ.RaftBound

/-!
# Counting distinct failed starts before a change of scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

def sub (D : Tower k p q) (P : p.Blocks → Story L N → Prop) (u : Story L N)
    (S : Finset q.Blocks) := (Bay.domain D S).filter (fun i => P i u)

def many (D : Tower k p q) (P : p.Blocks → Story L N → Prop) (o : ℕ)
    (i : q.Blocks) (u : Story L N) := o ≤ (sub D P u {i}).card

theorem sub_mem {i : p.Blocks} {S : Finset q.Blocks} :
    i ∈ sub D P u S ↔ D.up i ∈ S ∧ P i u := by simp [sub,Bay.domain,Shore.inside]

theorem piece (D : Tower k p q) (P : p.Blocks → Story L N → Prop) (u : Story L N)
    (S : Finset q.Blocks) :
    (sub D P u S).card = ∑ i ∈ S, (sub D P u {i}).card := by
  have he : sub D P u S = S.biUnion (fun i => sub D P u {i}) := by
    ext i; simp only [mem_biUnion,sub_mem,mem_singleton]
    constructor
    · exact fun h => ⟨_,h.1,rfl,h.2⟩
    rintro ⟨x,hx,rfl,hh⟩
    exact ⟨hx,hh⟩
  rw [he]
  apply card_biUnion
  intro i _ j _ h
  refine disjoint_left.mpr fun x hi hj => h ?_
  have hi' := mem_singleton.mp (sub_mem.mp hi).1
  have hj' := mem_singleton.mp (sub_mem.mp hj).1
  exact hi'.symm.trans hj'

theorem ample {S : Finset q.Blocks} (h : ∀ i ∈ S, many D P o i u) :
    S.card*o ≤ (sub D P u S).card := by
  rw [piece,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem small {S : Finset q.Blocks} (h : ∀ i ∈ S, ¬many D P o i u) :
    (sub D P u S).card ≤ S.card*o := by
  rw [piece,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (lt_of_not_ge (h i hi)).le

end XY.Square.Raft
