module

public import XXZ.WallCount

/-!
# Repair by emptying endpoints of doubly occupied bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {F G : Index (Edge L)} {m : ℝ}

def Clean (σ : Config (Site L)) : Prop := ∀ e : Edge L, ¬(σ e.1 ∧ σ (tip e))

def bad (σ : Config (Site L)) : Index (Edge L) := univ.filter fun e => σ e.1 ∧ σ (tip e)

def repair (σ : Config (Site L)) (i : Site L) : Bool :=
  if ∃ e ∈ bad σ, incident e i then false else σ i

theorem repair_clean (σ : Config (Site L)) : Clean (repair σ) := by
  rintro e ⟨he,ht⟩
  unfold repair at he ht
  split at he <;> [contradiction; skip]
  split at ht <;> [contradiction; skip]
  have h : e ∈ bad σ := mem_filter.mpr ⟨mem_univ _,he,ht⟩
  exact (by assumption : ¬∃ f ∈ bad σ, incident f e.1) ⟨e,h,Or.inl rfl⟩

theorem repair_stable (σ : Config (Site L)) {f : Edge L}
    (hf : f ∉ (bad σ).biUnion fun e => starAt e.1 ∪ starAt (tip e)) {x : Site L}
    (hx : incident f x) : repair σ x = σ x := by
  apply ite_eq_right
  rintro ⟨e,he,h⟩
  apply hf
  refine mem_biUnion.mpr ⟨e,he,mem_union.mpr ?_⟩
  rcases h with rfl|rfl
  · exact Or.inl (star_mem hx)
  · exact Or.inr (star_mem hx)

def Represents (F : Index (Edge L)) (m : ℝ) : Prop :=
  ∃ σ, walls σ ⊆ F ∧ 4*(volume L/2 - (countBits σ:ℝ)) = m

theorem repair_distance (hF : Represents F m) :
    ∃ σ, Clean σ ∧ ((walls σ ∆ F).card:ℝ) ≤ 4*(F.card - m) := by
  obtain ⟨σ,hs,hm⟩ := hF
  let S := (bad σ).biUnion fun e => starAt e.1 ∪ starAt (tip e)
  have hd : walls (repair σ) ∆ F ⊆ (F \ walls σ) ∪ S := by
    intro f hf
    by_cases ha : f ∈ S
    · exact mem_union_right _ ha
    have he : f ∈ walls (repair σ) ↔ f ∈ walls σ := by
      rw [mem_walls,mem_walls,repair_stable σ ha (Or.inl rfl),repair_stable σ ha (Or.inr rfl)]
    rw [mem_symmDiff,he] at hf
    exact mem_union_left _ (mem_sdiff.mpr (hf.resolve_left (fun hh => hh.2 (hs hh.1))))
  have hu : S.card ≤ (bad σ).card * 8 := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (g := fun _ => 8) fun _ _ => (card_union_le _ _).trans
      (Nat.add_le_add (star_bound _) (star_bound _))).trans_eq (by simp)
  have hn := (card_le_card hd).trans (card_union_le _ _)
  have hb : ((bad σ).card:ℝ) = ∑ e, double σ e := by rw [bad,← sum_boole]; rfl
  have hw := wall_cost σ
  rw [card_sdiff_of_subset hs] at hn
  have hle := card_le_card hs
  have ht : ((walls (repair σ) ∆ F).card:ℝ) + (walls σ).card ≤ F.card + (bad σ).card * 8 := by
    exact_mod_cast (show (walls (repair σ) ∆ F).card + (walls σ).card ≤ F.card + (bad σ).card * 8 by omega)
  exact ⟨_,repair_clean σ,by linarith [show ((walls σ).card:ℝ) ≤ F.card by exact_mod_cast hle]⟩

def rating (F : Index (Edge L)) : ℕ :=
  F.card * Fintype.card (Index (Edge L)) + (Fintype.equivFin _ F).val

theorem rating_le (h : rating F ≤ rating G) : F.card ≤ G.card := by
  by_contra! hn
  have ht := Nat.mul_le_mul_right (Fintype.card (Index (Edge L))) (show G.card+1 ≤ F.card from hn)
  rw [Nat.add_mul,one_mul] at ht
  unfold rating at h
  have := (Fintype.equivFin _ G).isLt
  omega

theorem rating_eq (h : rating F = rating G) : F = G := by
  have he := le_antisymm (rating_le h.le) (rating_le h.ge)
  unfold rating at h
  rw [he] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

theorem nearest (F : Index (Edge L)) :
    ∃ σ, Clean σ ∧ ∀ τ, Clean τ → rating (walls σ ∆ F) ≤ rating (walls τ ∆ F) := by
  classical
  have hn : (univ.filter (Clean (L := L))).Nonempty :=
    ⟨fun _ => false,mem_filter.mpr ⟨mem_univ _,fun _ => by simp⟩⟩
  obtain ⟨σ,hs,h⟩ := exists_min_image _ (fun σ => rating (walls σ ∆ F)) hn
  exact ⟨σ,(mem_filter.mp hs).2,fun τ ht => h τ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

def best (F : Index (Edge L)) := (nearest F).choose

def loss (F : Index (Edge L)) := walls (best F) ∆ F

theorem clean (F : Index (Edge L)) : Clean (best F) := (nearest F).choose_spec.1

theorem optimal (F : Index (Edge L)) (hs : Clean σ) :
    rating (loss F) ≤ rating (walls σ ∆ F) := (nearest F).choose_spec.2 σ hs

theorem distance_le (hF : Represents F m) : ((loss F).card:ℝ) ≤ 4*(F.card - m) := by
  obtain ⟨σ,hs,h⟩ := repair_distance hF
  exact le_trans (by exact_mod_cast rating_le (optimal F hs)) h

theorem best_bound (F : Index (Edge L)) :
    (walls (best F)).card ≤ F.card + (loss F).card := by
  refine (card_le_card ?_).trans (card_union_le F (loss F))
  intro e he
  by_cases h : e ∈ F
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨he,h⟩))

end XY.Square.Walls
