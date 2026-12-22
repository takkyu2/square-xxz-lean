module

public import XXZ.CrewValue

/-!
# One joining bond and a bounded number of turns in each selected cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

variable [NeZero B] [NeZero G]

theorem one_price (k : Bench M B G D) (hs : J.card ≤ G)
    (ho : ∃! a, a ∈ J ∧ a.1.2=false) :
    per B G * M.d ≤ ∏ a ∈ J, gain M D a := by
  have hh : ∏ a ∈ J, (if a.1.2 then (1:ℝ) else M.d) = M.d := by
    obtain ⟨a,⟨ha,hb⟩,hi⟩ := ho
    rw [prod_eq_single_of_mem a ha,hb,ite_eq_right (by decide)]
    intro b hb hn
    cases he : b.1.2
    · exact (hn (hi _ ⟨hb,he⟩)).elim
    rfl
  simp only [value k,prod_mul_distrib,prod_const,hh]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (factor_pos ..).le (factor_le ..) hs) M.scene.hd.le

structure Bundle (u : Story L N) (A : Finset p.Blocks) (G D : ℕ)
    (F : p.Blocks → Finset (Ticket L N)) : Prop where
  apart : Crew.apart (A.biUnion F)
  fresh : Crew.fresh u (A.biUnion F)
  size : ∀ i ∈ A, (F i).card ≤ G
  ticks : ∀ i ∈ A, ∀ a ∈ F i, a.2.card=D
  one : ∀ i ∈ A, ∃! a, a ∈ F i ∧ a.1.2=false
  separate : (A : Set p.Blocks).PairwiseDisjoint F

end XY.Square.Crew
