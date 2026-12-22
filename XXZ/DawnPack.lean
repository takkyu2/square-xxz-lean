module

public import XXZ.DawnRisk

/-!
# Extracting a separated subfamily on a torus of arbitrary size
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

def free (p : Layout L N) (S : Finset p.Blocks) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬meet p i j

theorem pack (p : Layout L N) (T : Finset p.Blocks) :
    ∃ S ⊆ T, free p S ∧ T.card ≤ 729*S.card := by
  let A := T.powerset.filter (free p)
  have hn : A.Nonempty := ⟨∅,by simp [A,free]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image A Finset.card hn
  obtain ⟨hs,hf⟩ := mem_filter.mp hS
  have hst := mem_powerset.mp hs
  have hd (i : p.Blocks) (hi : i ∈ T) : ∃ j ∈ S, meet p j i := by
    by_contra! hb
    have hn : i ∉ S := fun h => hb _ h (meet_self ..)
    have hu : free p (insert i S) := by
      intro x hx' y hy' hxy hm
      rcases mem_insert.mp hx' with rfl|hx <;> rcases mem_insert.mp hy' with rfl|hy
      · exact hxy rfl
      · exact hb _ hy hm.symm
      · exact hb _ hx hm
      exact hf _ hx _ hy hxy hm
    have hh := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hst),hu⟩)
    simp [card_insert_of_notMem hn] at hh
  let f : p.Blocks × Box × Box → p.Blocks :=
    fun z => z.1 + delta p z.2.1 + delta p z.2.2
  have hc : T ⊆ (S ×ˢ (univ : Finset (Box × Box))).image f := by
    intro i hi
    obtain ⟨j,hj,k,hk,hl⟩ := hd i hi
    obtain ⟨x,hx⟩ := move_box hk
    obtain ⟨y,hy⟩ := move_box hl.swap
    exact mem_image.mpr ⟨(j,x,y),by simp [hj],by simp [f,hx,hy]⟩
  refine ⟨S,hst,hf,((card_le_card hc).trans card_image_le).trans ?_⟩
  rw [card_product,card_univ,mul_comm]
  norm_num [Box,Dir]

end XY.Square.Dawn
