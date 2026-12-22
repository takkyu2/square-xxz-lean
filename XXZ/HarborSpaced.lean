module

public import XXZ.HarborWish

/-!
# Preserving earlier hits in separate time windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {P : ListOf L N} {d : Wish L N}

def spaced (P : ListOf L N) :=
  ∀ d ∈ P, ∀ f ∈ P, d ≠ f → Disjoint d.1 f.1

def allow (v : Story L N) (E : Story L N → Prop) (P : ListOf L N) :=
  ∀ d ∈ P, ∀ i ∈ spare v d, AllowedAt E i d.2

omit [NeZero N] in
theorem active_same {j : Fin N} (hj : j ∉ d.1) (u : Story L N) (l : Letter L) :
    active d (change u j l) ↔ active d u := by
  unfold active
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [change_other (show i ≠ j from fun h => hj (h ▸ hi))]

omit [NeZero N] in
theorem restrict (h : allow v E (insert d P)) (hs : spaced (insert d P)) (hd : d ∉ P) :
    ∀ i ∈ spare v d, AllowedAt (fun u => E u ∧ good P u) i d.2 := by
  intro i hi
  have hh := h d (mem_insert_self ..) i hi
  have hu (u : Story L N) (l : Letter L) : good P (change u i l) ↔ good P u := by
    refine forall_congr' fun f => forall_congr' fun hf => active_same ?_ _ _
    have hn : d ≠ f := fun he => hd (he ▸ hf)
    exact disjoint_left.mp (hs _ (mem_insert_self ..) _ (mem_insert_of_mem hf) hn)
      (mem_filter.mp hi).1
  exact ⟨fun u hi ht => ⟨hh.1 u hi ht.1,(hu _ _).mpr ht.2⟩,
    fun u hi k ht => ⟨hh.2 u hi k ht.1,(hu _ _).mp ht.2⟩⟩

end XY.Square.Harbor
