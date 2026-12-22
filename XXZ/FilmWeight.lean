module

public import XXZ.FilmCharge

/-!
# Rounding allowance for the two projected observables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


theorem norm_entry {c : ℝ} {A : Mat X} (h : NormBound A c) (i j : X) : |A i j| ≤ c := by
  have hh := h.2 (Pi.single j 1)
  simp [mulVec_single] at hh
  have hz : A i j * A i j ≤ c^2 := by
    refine le_trans ?_ hh
    exact single_le_sum (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _) (mem_univ i)
  exact abs_le.mpr (by constructor <;> nlinarith [h.1])

theorem TestedAt.entry {D A E : Mat (Row n)} (h : TestedAt D A E) (x y : Row n) :
    |A x y| ≤ 46 ∧ |E x y| ≤ 46 := by
  have hd := norm_entry h.certified.sizeK x y
  have ha := norm_entry h.certified.sizeA x y
  have he := norm_entry h.error x y
  rw [Matrix.sub_apply,tol,abs_le] at he
  rw [abs_le] at hd
  exact ⟨by linarith only [ha],abs_le.mpr (by constructor <;> linarith only [hd,he])⟩

theorem Accurate.close {zs : Rows} {Z : Mat (Row (k+1+k))}
    (h : Accurate k zs Z) (hk : k ≤ 3)
    {A : Mat (Row (k+1+k))} (ha : ∀ i j, |A i j| ≤ 46) :
    |Strip.Transfer.inner (decoded k zs) A - Strip.Transfer.inner Z A| ≤ 1/10^12 := by
  rw [inner_eq,inner_eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let c : ℝ := 1/10^18 * 46
  refine le_trans (b := ∑ _ : Row (k+1+k), ∑ _ : Row (k+1+k), c) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (h.2 i j) (ha i j) (abs_nonneg _) (by positivity)
  · have hc := Fintype.card_congr (boundaryCode k)
    simp only [sum_const,card_univ,hc,Fintype.card_fin,nsmul_eq_mul,c]
    interval_cases k <;> norm_num

end SquareBand.Film
