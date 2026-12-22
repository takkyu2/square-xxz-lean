module

public import XXZ.BrookPanel

/-!
# Area of a face and detection of a change in block index
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def last (k : ℕ) [NeZero k] : Fin k := ⟨k-1,Nat.sub_lt (NeZero.pos k) one_pos⟩

theorem at_end (q : Facet.Partition N) (i : Fin q.count) (j : Fin q.width) :
    Region.index q (slot q.size (i,j) + 1) = i ∨
    Region.index q (slot q.size (i,j) + 1) = i+1 ∧ j = last q.width := by
  by_cases h : j.val+1 < q.width
  · left; rw [← slot_step q i j h,index_eq]
  right
  rw [slot_end q i j (by omega),index_eq]
  exact ⟨rfl,Fin.ext (show j.val = q.width-1 by omega)⟩

theorem tally_set (P : X → Prop) (S : Finset X) (h : ∀ x, P x ↔ x ∈ S) :
    tally P = S.card := by
  unfold tally
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,h]

variable (p : Layout L N)

theorem layers :
    tally (fun j : p.Inner => j.1 = last p.t.width) = p.x.width * p.y.width := by
  rw [tally_set _ ({last p.t.width} ×ˢ univ) (by
    intro j; simp only [mem_product,mem_singleton,mem_univ,and_true]),card_product]
  simp only [card_univ,card_singleton,Fintype.card_prod,Fintype.card_fin,one_mul]

omit [NeZero N] in
theorem columns :
    tally (fun j : p.Inner => j.2.1 = last p.x.width) = p.t.width * p.y.width := by
  rw [tally_set _ (univ ×ˢ ({last p.x.width} ×ˢ univ)) (by
    intro j; simp only [mem_product,mem_singleton,mem_univ,true_and,and_true]),card_product]
  simp only [card_univ,card_singleton,Fintype.card_fin,card_product,one_mul]

omit [NeZero N] in
theorem rows :
    tally (fun j : p.Inner => j.2.2 = last p.y.width) = p.t.width * p.x.width := by
  rw [tally_set _ (univ ×ˢ (univ ×ˢ {last p.y.width})) (by
    intro j; simp only [mem_product,mem_singleton,mem_univ,true_and]),card_product]
  simp only [card_univ,card_singleton,Fintype.card_fin,card_product,mul_one]

end XY.Square.Brook
