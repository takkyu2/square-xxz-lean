module

public import XXZ.HeightBridge
public import XXZ.TileEmbed

/-!
# Discarding small upper and lower tails of cell values
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}

theorem bottom (f : Y → ℝ) (hb : b ≤ A.card) :
    ∃ B ⊆ A, B.card = b ∧ ∀ i ∈ B, ∀ j ∈ A, j ∉ B → f i ≤ f j := by
  induction b generalizing A with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ b ih =>
    obtain ⟨x,hx,hm⟩ := A.exists_min_image f (card_pos.mp (by omega))
    obtain ⟨B,hB,hc,hl⟩ := ih (A:=A.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hn : x ∉ B := fun he => notMem_erase _ _ (hB he)
    refine ⟨insert x B,insert_subset hx (hB.trans (erase_subset ..)),by rw [card_insert_of_notMem hn,hc],?_⟩
    intro i hi j hj h
    rw [mem_insert,not_or] at h
    rcases mem_insert.mp hi with rfl|hi
    · exact hm _ hj
    exact hl i hi j (mem_erase.mpr ⟨h.1,hj⟩) h.2

def Span (f : Y → ℝ) (c : ℝ) (B C : Finset Y) :=
  ∃ i ∈ B, ∃ j ∈ C, f i ≤ c*f j

theorem same (hf : ∀ i ∈ A, 0 ≤ f i) (hB : B ⊆ A) (hc : 1 ≤ c) (h : ¬Disjoint B C) :
    Span f c B C := by
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  exact ⟨i,hi,i,hj,le_mul_of_one_le_left (hf i (hB hi)) hc⟩

theorem narrow (hb : b ≤ A.card) (hc : 0 ≤ c)
    (hs : ∀ B ∈ A.powersetCard b, ∀ C ∈ A.powersetCard b, Span f c B C) :
    ∃ U ⊆ A, A.card ≤ U.card+2*b ∧ ∀ i ∈ U, ∀ j ∈ U, f i ≤ c*f j := by
  obtain ⟨B,hB,he,hh⟩ := bottom (fun i => -f i) hb
  obtain ⟨C,hC,hl,hg⟩ := bottom f hb
  obtain ⟨x,hx,y,hy,h⟩ := hs B (mem_powersetCard.mpr ⟨hB,he⟩) C (mem_powersetCard.mpr ⟨hC,hl⟩)
  refine ⟨A \ (B ∪ C),sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (union_subset hB hC)]
    have := card_union_le B C
    omega
  intro i hi j hj
  simp only [Finset.mem_sdiff,Finset.mem_union,not_or] at hi hj
  exact (neg_le_neg_iff.mp (hh _ hx _ hi.1 hi.2.1)).trans
    (h.trans (mul_le_mul_of_nonneg_left (hg _ hy _ hj.1 hj.2.2) hc))

end XY.Square.Weave
