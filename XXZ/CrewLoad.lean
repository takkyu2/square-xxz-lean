module

public import XXZ.CrewMore

/-!
# The number of occupied ticks after insertion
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

omit [NeZero N] in
theorem Fill.load (h : Fill u J v) : Harbor.work v ≤ Harbor.work u + J.card := by
  choose f he hu using (fun a : J => show ∃ i, (i ∈ a.val.2 ∧ v i=some a.val.1) ∧
    ∀ j, (j ∈ a.val.2 ∧ v j=some a.val.1) → j=i from h.once _ a.property)
  have hs : (univ.filter fun i => v i ≠ none) ⊆
      (univ.filter fun i => u i ≠ none) ∪ (univ.image f) := by
    intro i hi
    by_cases hh : u i=v i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [hh]; exact (mem_filter.mp hi).2⟩)
    obtain ⟨a,ha,hk,hl⟩ := h.only _ hh
    exact mem_union_right _ (mem_image.mpr ⟨⟨a,ha⟩,mem_univ _,(hu ⟨a,ha⟩ _ ⟨hk,hl⟩).symm⟩)
  refine ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans_eq (by simp)

def idle (v : Story L N) (a : Ticket L N) := a.2.filter (fun i => v i=none)

omit [NeZero N] in
theorem idle_count (a : Ticket L N) (v : Story L N) :
    a.2.card ≤ (idle v a).card+Harbor.work v := by
  have hs : a.2 ⊆ idle v a ∪ (univ.filter fun i => v i ≠ none) := by
    intro i hi
    by_cases hv : v i=none <;> simp [idle,hv,hi]
  exact (card_le_card hs).trans (card_union_le ..)

end XY.Square.Crew
