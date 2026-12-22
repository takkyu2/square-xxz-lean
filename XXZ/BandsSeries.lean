module

public import XXZ.BandsRange

/-!
# Assembling consecutive rows and shells with explicit output integers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def segment (s : ℕ) (f : ℕ → Note) : Note :=
  (isum s (fun i => (f (s+i)).1),isum s (fun i => (f (s+i)).2))

theorem by_lines {P : Program} {s : ℕ} (f : ℕ → Note)
    (hf : ∀ i < s, RowPaid P n (s+i) (f (s+i))) :
    paid P n s (segment s f) := by
  refine paid_of_rows (f:=f) ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    simpa only [Nat.add_sub_of_le h₁] using hf (i-s) (by omega)
  rw [sum_Ico_eq_sub _ (by omega : s ≤ 2*s),two_mul,sum_range_add,add_sub_cancel_left]
  ext <;> simp only [segment,isum_eq,Prod.fst_sum,Prod.snd_sum]

theorem close_series {P : Program} {x y : Note}
    (h : Account P Bank Bank (39/2000000) x) (he : (x == y) = true) :
    Pays Bank P (finalBill y) :=
  close_account (eq_of_beq he ▸ h)

end XY.Square.Bands.Ledger
