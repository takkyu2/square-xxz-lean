module

public import XXZ.TileCore

/-!
# Two separated failures in a block produce binary witness sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

abbrev Leaves := Finset Point

def pairs (n : ℕ) := (grid n ×ˢ grid n).filter fun v => ¬Near v.1 v.2

theorem pairs_iff {a : Point × Point} :
    a ∈ pairs n ↔ (Grid n a.1 ∧ Grid n a.2) ∧ ¬Near a.1 a.2 := by simp [pairs]

def records (b : ℕ → ℕ) : ℕ → Point → Finset Leaves
  | 0, o => {{o}}
  | j+1, o => (pairs (b j)).biUnion fun v =>
      let r := fun i => records b j (loc o (units b j) i)
      ((r v.1) ×ˢ (r v.2)).image (fun p => p.1 ∪ p.2)

def countRec (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => b j ^ 4 * countRec b j ^ 2

theorem record_count (b : ℕ → ℕ) (j : ℕ) (o : Point) :
    (records b j o).card ≤ countRec b j := by
  induction j generalizing o with
  | zero => simp [records,countRec]
  | succ j ih =>
    have he : (pairs (b j)).card ≤ b j ^ 4 :=
      (card_filter_le ..).trans (by rw [card_product,grid_card]; exact le_of_eq (by ring))
    rw [records,countRec]
    apply card_biUnion_le.trans
    apply le_trans (b:=∑ _i ∈ pairs (b j), countRec b j ^ 2)
    · refine sum_le_sum fun i _ => card_image_le.trans ?_
      rw [card_product,sq]
      exact Nat.mul_le_mul (ih _) (ih _)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ he

theorem parent {A B : Leaves} (hu : Grid (b j) u) (hv : Grid (b j) v)
    (hn : ¬Near u v) (ha : A ∈ records b j (loc o (units b j) u))
    (hc : B ∈ records b j (loc o (units b j) v)) :
    A ∪ B ∈ records b (j+1) o := by
  rw [records]
  exact mem_biUnion.mpr ⟨(u,v),pairs_iff.mpr ⟨⟨hu,hv⟩,hn⟩,mem_image.mpr
    ⟨(A,B),mem_product.mpr ⟨ha,hc⟩,rfl⟩⟩

theorem failed (h : ¬Live b P j o) :
    ∃ A ∈ records b j o, ∀ i ∈ A, ¬P i := by
  induction j generalizing o with
  | zero =>
    exact ⟨{o},by simp [records],by simpa using (show ¬P o from h)⟩
  | succ j ih =>
    rw [Live,not_not] at h
    obtain ⟨u,v,hu,hv,ha,hc,hn⟩ := h
    obtain ⟨A,hA,h₁⟩ := ih ha
    obtain ⟨B,hB,h₂⟩ := ih hc
    exact ⟨A ∪ B,parent hu hv hn hA hB,fun x hx =>
      (mem_union.mp hx).elim (h₁ x) (h₂ x)⟩

theorem branches {S : Leaves} (h : S ∈ records b (j+1) o) :
    ∃ u v A B, Grid (b j) u ∧ Grid (b j) v ∧ ¬Near u v ∧
    A ∈ records b j (loc o (units b j) u) ∧
    B ∈ records b j (loc o (units b j) v) ∧ S = A ∪ B := by
  rw [records] at h
  obtain ⟨⟨u,v⟩,hp,h⟩ := mem_biUnion.mp h
  obtain ⟨⟨hu,hv⟩,hn⟩ := pairs_iff.mp hp
  obtain ⟨⟨A,B⟩,hr,rfl⟩ := mem_image.mp h
  exact ⟨u,v,A,B,hu,hv,hn,(mem_product.mp hr).1,(mem_product.mp hr).2,rfl⟩

theorem enclosed {S : Leaves} (h : S ∈ records b j o) : ∀ i ∈ S, Inside (units b j) o i := by
  induction j generalizing o S with
  | zero =>
    simp only [records,mem_singleton] at h
    simp [h,Inside,units]
  | succ j ih =>
    obtain ⟨u,v,A,B,hu,hv,_,ha,hc,rfl⟩ := branches h
    intro i hi
    exact (mem_union.mp hi).elim (fun hx => (ih ha i hx).lift hu)
      (fun hx => (ih hc i hx).lift hv)

theorem apart {A B : Leaves} (ha : A ∈ records b j (loc o (units b j) u))
    (hc : B ∈ records b j (loc o (units b j) v)) (hn : ¬Near u v) :
    ∀ x ∈ A, ∀ y ∈ B, Far (units b j) x y :=
  fun _ hx _ hy => split_far hn (enclosed ha _ hx) (enclosed hc _ hy)

theorem leaves {S : Leaves} (h : S ∈ records b j o) : S.card = 2^j := by
  induction j generalizing o S with
  | zero =>
    simp only [records,mem_singleton] at h
    simp [h]
  | succ j ih =>
    obtain ⟨u,v,A,B,_,_,hn,ha,hc,rfl⟩ := branches h
    have hd : Disjoint A B := disjoint_left.mpr fun i hi hi' => by
      have := apart ha hc hn i hi i hi'
      unfold Far at this
      omega
    rw [card_union_of_disjoint hd,ih ha,ih hc,pow_succ,mul_two]

end XY.Square.Tile
