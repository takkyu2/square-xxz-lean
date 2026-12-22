module

public import XXZ.WeaveRank

/-!
# From simultaneous deletion tests to comparisons of retained cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}

structure Plot (U : Y → Finset (Site L)) (A : Finset Y) (T : Finset (Site L)) (n s : ℕ) : Prop where
  sub : ∀ i ∈ A, U i ⊆ T
  card : ∀ i ∈ A, (U i).card = s
  separate : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)
  near : ∀ i ∈ A, ∀ x ∈ U i, ∀ y ∈ U i, Close n x y

theorem Plot.size (hp : Plot U A T n s) (hB : B ⊆ A) :
    (B.biUnion U).card = B.card*s := by
  have h : (B:Set Y).PairwiseDisjoint U := fun i hi j hj => hp.separate i (hB hi) j (hB hj)
  rw [card_biUnion h,sum_congr rfl (g:=fun _ => s) (fun i hi => hp.card i (hB hi)),sum_const,nsmul_eq_mul,Nat.cast_id]

theorem Plot.disjoint (hp : Plot U A T n s) (hB : B ⊆ A) (hC : C ⊆ A) (hd : Disjoint B C) :
    Disjoint (B.biUnion U) (C.biUnion U) := by
  rw [disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  exact fun j hj => hp.separate _ (hB hi) _ (hC hj) (fun e => disjoint_left.mp hd hi (e.symm ▸ hj))

def Remain (r : ℝ) (B F : Finset Y) :=
  F ⊆ B ∧ 2*((B.card:ℝ)-F.card) ≤ r^2*B.card

theorem Remain.refl (r : ℝ) (B : Finset Y) : Remain r B B := ⟨Subset.rfl,by rw [sub_self,mul_zero]; positivity⟩

theorem Plot.keep (hp : Plot U A T n s) (hB : B ⊆ A) (hr : Remain r B F) :
    Remain r (B.biUnion U) (F.biUnion U) := by
  refine ⟨biUnion_subset_biUnion_of_subset_left _ hr.1,?_⟩
  rw [hp.size hB,hp.size (hr.1.trans hB),Nat.cast_mul,Nat.cast_mul,← sub_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr.2 (by positivity)

theorem mass_loss (h : Remain r B F) (g : Remain r C G) :
    (B.card:ℝ)*C.card - F.card*(G.card:ℝ) ≤ r^2*((B.card:ℝ)*C.card) := by
  have h₁ := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α:=ℝ) C.card)
  have h₂ := mul_le_mul_of_nonneg_right g.2 (Nat.cast_nonneg (α:=ℝ) B.card)
  have hh := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h.1)))
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card g.1)))
  linarith only [h₁,h₂,hh]

def checked (ψ : Wave (Site L)) (U : Y → Finset (Site L)) (B C : Finset Y)
    (a r : ℝ) (k : ℕ) (σ : Config (Site L)) :=
  Disjoint B C → Deletion.survives ψ (B.biUnion U) (C.biUnion U)
    (Deletion.rate (B.biUnion U) (C.biUnion U)) a r k σ

def mark (ψ : Wave (Site L)) (j : Site L) (D : ℝ) (σ : Config (Site L))
    (U : Y → Finset (Site L)) := fun i => value ψ j D σ (U i)

theorem Plot.span (hp : Plot U A T n s) (h : Scene ψ j T D c n σ) (ha : 0 < a) (hk : 0 < k)
    (hB : B ⊆ A) (hC : C ⊆ A) (hd : Disjoint B C) (hb : Remain r B F) (hg : Remain r C G)
    (he : checked ψ U B C a r k σ) :
    Span (mark ψ j D σ U) (fee a c k) F G := by
  have hu := hp.keep hB hb
  have hv := hp.keep hC hg
  obtain ⟨z,hz,x,hx,hh⟩ := Deletion.pair (he hd) hu.1 hv.1 (Deletion.loss hu.1 hv.1 (mass_loss hu hv))
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hz
  obtain ⟨l,hl,ht⟩ := mem_biUnion.mp hx
  have hi' := hB (hb.1 hi)
  have hl' := hC (hg.1 hl)
  exact ⟨i,hi,l,hl,h.bridge (hp.sub _ hi') (hp.sub _ hl')
    (hp.separate i hi' l hl' (fun e => disjoint_left.mp hd (hb.1 hi) (e.symm ▸ hg.1 hl)))
    (hp.near i hi') hr ht ha hk hh⟩

end XY.Square.Weave
