module

public import XXZ.GaleTest

/-!
# Counting marked times without multiplicity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {D : MeshSet L N} {T : Times N}

def seen (D : MeshSet L N) (u : Story L N) (i : Fin N) :=
  ∃ m, u i = some m ∧ m ∈ D i

def marks (D : MeshSet L N) (u : Story L N) := univ.filter (seen D u)

omit [NeZero N] in
theorem count_eq (D : MeshSet L N) (u : Story L N) :
    Crown.hits D u = (marks D u).card := by
  rw [Crown.hits,marks,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    obtain ⟨m,he,hm⟩ := hi
    simp [he,accept,hm]
  rename_i hi
  cases he : u i with
  | none => rfl
  | some m =>
    have hh : m ∉ D i := fun hm => hi ⟨_,he,hm⟩
    simp [accept,hh]

omit [NeZero N] in
theorem seen_one (h : seen D u i) : 1 ≤ Crown.hits D u := by
  rw [count_eq]
  exact_mod_cast (card_pos.mpr (show (marks D u).Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩))

omit [NeZero N] in
theorem seen_unique (h : Crown.hits D u < 2) {k : Fin N}
    (hi : seen D u i) (hk : seen D u k) : i=k := by
  rw [count_eq] at h
  have hh : (marks D u).card < 2 := by exact_mod_cast h
  exact card_le_one.mp (show (marks D u).card ≤ 1 by omega)
    i (mem_filter.mpr ⟨mem_univ _,hi⟩) k (mem_filter.mpr ⟨mem_univ _,hk⟩)

end XY.Square.Gale
