module

public import XXZ.HarborVisits

/-!
# Allowance under failures in other inspection cells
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

def used (P : ListOf L N) : Mask L N :=
  P.biUnion fun d => d.1 ×ˢ {d.2}

omit [NeZero N] in
theorem used_mem {d : Wish L N} {P : ListOf L N} (hd : d ∈ P) (hi : i ∈ d.1) :
    (i,d.2) ∈ used P :=
  mem_biUnion.mpr ⟨d,hd,mem_product.mpr ⟨hi,mem_singleton_self _⟩⟩

variable {P : ListOf L N} {D : Mask L N}

omit [NeZero N] in
theorem monotone (hu : u i = none) (hv : good P u) :
    good P (change u i (some m)) := by
  intro d hd
  obtain ⟨j,hj,he⟩ := hv d hd
  have hn : j ≠ i := by rintro rfl; rw [hu] at he; contradiction
  exact ⟨j,hj,by rw [change_other hn,he]⟩

omit [NeZero N] in
theorem unused (hh : (i,m) ∉ used P) (hv : good P (change u i (some m))) :
    good P u := by
  intro d hd
  obtain ⟨j,hj,he⟩ := hv d hd
  by_cases hj' : j = i
  · subst j
    rw [change_self,Option.some.injEq] at he
    exact (hh (he.symm ▸ used_mem hd hj)).elim
  exact ⟨j,hj,by rwa [change_other hj'] at he⟩

omit [NeZero N] in
theorem allow_rub (h : used P ⊆ D) : allow v (fun u => rub D u = v) P := by
  intro d hd j hj
  have hm := h (used_mem hd (mem_filter.mp hj).1)
  constructor
  · intro u hu he
    exact (rub_add hu hm).trans he
  intro u hu k he
  have hk : (j,k) ∈ D := rub_idle (he.symm ▸ (mem_filter.mp hj).2) (change_self ..)
  exact (rub_add hu hk).symm.trans he

omit [NeZero N] in
theorem allow_fail {Q : ListOf L N} (he : Disjoint (used P) (used Q)) (ha : allow v E P) :
    allow v (fun u => E u ∧ ¬good Q u) P := by
  intro d hd j hj
  have hh := ha _ hd _ hj
  have hn := disjoint_left.mp he (used_mem hd (mem_filter.mp hj).1)
  exact ⟨fun u hu h => ⟨hh.1 u hu h.1,fun hz => h.2 (unused hn hz)⟩,
    fun u hu m h => ⟨hh.2 u hu m h.1,fun hz => h.2 (monotone hu hz)⟩⟩

end XY.Square.Harbor
