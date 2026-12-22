module

public import XXZ.BandsRow

/-!
# Exact multiplicities on the diagonal and in the two open half-squares
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

theorem oriented_stack (n : ℕ) (g : Box → Note) :
    ∑ z ∈ stack n, g (orient z) = ∑ I ∈ range n, rowTotal I (fun J => g (I,J)) := by
  unfold stack rowTotal
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← ih,sum_product,sum_product,sum_range_succ]
    simp only [sum_range_succ,sum_add_distrib]
    have h₁ (i : ℕ) (hi : i ∈ range n) : g (orient (i,n)) = g (n,i) := by
      simp [orient,max_eq_right (mem_range.mp hi).le,min_eq_left (mem_range.mp hi).le]
    have h₂ (i : ℕ) (hi : i ∈ range n) : g (orient (n,i)) = g (n,i) := by
      simp [orient,max_eq_left (mem_range.mp hi).le,min_eq_right (mem_range.mp hi).le]
    have h₃ (i : ℕ) (hi : i ∈ range n) : factorAt n i • g (n,i) = g (n,i) + g (n,i) := by
      rw [factorAt,ite_eq_right (mem_range.mp hi).ne',two_smul]
    rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃,sum_add_distrib]
    rw [show orient (n,n) = (n,n) by simp [orient],show factorAt n n = 1 by simp [factorAt],one_smul]
    abel

theorem oriented_shell (s : ℕ) (g : Box → Note) :
    ∑ z ∈ shell s, g (orient z) =
      ∑ I ∈ Ico s (2*s), rowTotal I (fun J => g (I,J)) := by
  have h : s ≤ 2*s := by omega
  have hs : stack s ⊆ stack (2*s) := product_subset_product (range_mono h) (range_mono h)
  rw [shell,sum_sdiff_eq_sub hs,oriented_stack,oriented_stack,sum_Ico_eq_sub _ h]

def paid (P : Program) (n s : ℕ) (v : Note) :=
  ∃ g : Box → Note, (∀ z ∈ wedge s, Recorded P n z.1 z.2 (g z)) ∧
    v = ∑ z ∈ shell s, g (orient z)

theorem paid_of_rows {P : Program} {s : ℕ} {v : Note} {f : ℕ → Note}
    (hr : ∀ I ∈ Ico s (2*s), RowPaid P n I (f I))
    (he : v = ∑ I ∈ Ico s (2*s), f I) :
    paid P n s v := by
  choose! R hv hf using hr
  refine ⟨fun z => R z.1 z.2,?_,?_⟩
  · intro z hz
    obtain ⟨hh,hj⟩ := mem_filter.mp hz
    obtain ⟨hu,hl⟩ := mem_sdiff.mp hh
    have hi := mem_range.mp (mem_product.mp hu).1
    have hs : s ≤ z.1 := by
      by_contra! hlt
      exact hl (mem_product.mpr ⟨mem_range.mpr hlt,mem_range.mpr (hj.trans_lt hlt)⟩)
    exact hv _ (mem_Ico.mpr ⟨hs,hi⟩) _ hj
  rw [he,oriented_shell s (fun z => R z.1 z.2)]
  exact sum_congr rfl hf

end XY.Square.Bands.Ledger
