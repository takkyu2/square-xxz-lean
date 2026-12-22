module

public import XXZ.Sheet.Strip.Interval
public import XXZ.Sheet.Bath.Certified

/-!
# Soundness of compressed boundary data

The real weight vector may be scaled by a common positive constant. We
use the unscaled integers. The tested two-sided matrix is the exact
solution of the boundary equation. The rounded matrix only bounds it.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Reflection

variable {n a w S D : ℕ} {p q z : List ℕ}

def realWeight (n : ℕ) (p : List ℕ) (i : Fin n) : ℝ := coordinate p i

theorem weight_pos (hp : p.length = n) (ht : weightTest D p = true) (i : Fin n) :
    0 < realWeight n p i :=
  Nat.cast_pos.mpr (weightTest.entry hp ht i).1

theorem realWeight_diag (n : ℕ) (p : List ℕ) :
    diagonal (realWeight n p) = liftInt (weights n p) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [realWeight,coordinate,weights,liftInt]
  · simp [h,weights,liftInt]

theorem boundary_entry (n a S : ℕ) (p q : List ℕ) (i j : Fin n) :
    boundary (realRect n n a (2*S) q) (realWeight n p) i j =
      (gramW n a p q i j : ℝ) / denom S (coordinate p i) (coordinate p j) / S := by
  rw [boundary, Matrix.of_apply, realRect,realWeight_diag,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,← liftInt_transpose,← liftInt_mul,
    ← liftInt_mul, Matrix.smul_apply, Matrix.smul_apply]
  simp only [smul_eq_mul, realWeight,denom,liftInt,gramW,Matrix.of_apply,
    Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_natCast,
    div_eq_mul_inv,mul_inv]
  ring

theorem floor_error (x y : ℤ) (hy : 0 < y) :
    |(x:ℝ) / y - (↑(x/y):ℝ)| ≤ 1 := by
  have h : (0:ℝ) < y := by exact_mod_cast hy
  have hl : (↑(x/y):ℝ) ≤ x / (y:ℝ) :=
    (le_div_iff₀ h).mpr (by exact_mod_cast Int.ediv_mul_le x hy.ne')
  have hr : (x:ℝ) / y < (↑(x/y):ℝ)+1 :=
    (div_lt_iff₀ h).mpr (by exact_mod_cast Int.lt_ediv_add_one_mul_self x hy)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem Interval.close (h : Interval n a w S p q 0 n z) (hs : 0 < S)
    (hp : p.length = n) (ht : weightTest D p = true) (i j : Fin n) :
    |boundary (realRect n n a (2*S) q) (realWeight n p) i j - realRect n n w S z i j|
      ≤ 1 / (S:ℝ) := by
  have hd : 0 < denom S (coordinate p i) (coordinate p j) := by
    have hi := (weightTest.entry hp ht i).1
    have hj := (weightTest.entry hp ht j).1
    unfold denom
    positivity
  rw [boundary_entry, realRect,Matrix.smul_apply,smul_eq_mul, liftInt, Matrix.of_apply, h.value,
    ← div_eq_inv_mul, ← sub_div, abs_div,abs_of_pos (show (0:ℝ) < S by positivity)]
  exact div_le_div_of_nonneg_right (floor_error _ _ hd) (by positivity)

theorem realRect_row {c : ℕ} (hs : 0 < S)
    (h : ∀ i, ∑ j, |matrix n n w z i j| ≤ (c:ℤ) * S) (i : Fin n) :
    ∑ j, |realRect n n w S z i j| ≤ (c:ℝ) := by
  have he : ∑ j, |(matrix n n w z i j : ℝ)| ≤ (c:ℝ) * S := by exact_mod_cast h i
  simp only [realRect,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv,
    abs_of_nonneg (show (0:ℝ) ≤ S by positivity), ← Finset.mul_sum, liftInt, Matrix.of_apply]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (S:ℝ)), mul_comm]
  exact he

theorem Interval.certified {X : Type} [Fintype X] [DecidableEq X] {neg : Bool}
    (h : Interval n a w S p q 0 n z) (hs : 0 < S) (hn : n ≤ S)
    (hp : p.length = n) (ht : weightTest D p = true)
    (hqt : (matrix n n a q)ᵀ = parity neg • matrix n n a q)
    (hC : ∀ i, ∑ j, |matrix n n a q i j| ≤ 22 * (↑(2*S:ℕ):ℤ))
    (U : Matrix X (Fin n) ℝ) (hu : (1 - Uᴴ * U).PosSemidef) :
    Bath.Certified (U * boundary (realRect n n a (2*S) q) (realWeight n p) * Uᴴ)
      (U * realRect n n a (2*S) q * Uᴴ) := by
  apply Bath.certified _ _ (weight_pos hp ht) (realRect_parity _ hqt) U hu _ _
    (Nat.cast_pos.mpr hs) (by simpa using (Nat.cast_le (α := ℝ)).mpr hn) (h.close hs hp ht)
  · simpa using realRect_row (c := 22) (by positivity : 0 < 2*S) (by simpa using hC)
      (n := n) (w := a) (z := q)
  · simpa using realRect_row (c := 44) hs (by simpa using h.bound) (n := n) (w := w) (z := z)

end Strip.Lanes

end SquareBand
