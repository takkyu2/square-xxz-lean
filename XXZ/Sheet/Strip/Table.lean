module

public import XXZ.Sheet.Strip.Station
public import XXZ.Sheet.Strip.Check

/-!
# Connecting integer contractions to real spin tensors

The same tensor is used for both Gram tests. Its entrance and exit indices
are the first and second matrix indices. The physical symbol indexes the
list of matrices. All statements here hold at arbitrary positive scales.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip
open Matrix Finset Lanes

variable {r w n : ℕ}

def overReal (A : Rect r r) : Mat (Fin r) := Matrix.of fun i j => (A i j : ℝ)

theorem overReal_mul (A B : Rect r r) :
    overReal (A*B) = overReal A * overReal B := by
  ext i j
  simp [overReal, Matrix.mul_apply]

theorem overReal_tr (A : Rect r r) :
    overReal Aᵀ = (overReal A)ᴴ := by
  ext i j
  simp [overReal]

theorem overReal_sum {ι : Type} (s : Finset ι) (f : ι → Rect r r) :
    overReal (∑ i ∈ s, f i) = ∑ i ∈ s, overReal (f i) := by
  ext i j
  simp [overReal, Matrix.sum_apply]

def column (r w n : ℕ) (S : ℝ) (ss : Slices) (i : Fin n) : Mat (Fin r) :=
  S⁻¹ • overReal (atSlice r w ss i)

def prob (r : ℕ) (D : ℝ) (p : List ℕ) (i : Fin r) : ℝ := (p[i.val]?.getD 0 : ℝ) / D

theorem prob_scaled (D : ℝ) (p : List ℕ) :
    diagonal (prob r D p) = D⁻¹ • overReal (weights r p) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [prob, overReal, weights, div_eq_mul_inv, mul_comm]
  · simp [h, overReal, weights]

theorem column_gram {ss : Slices} (h : ss.length = n) (r w : ℕ) (S : ℝ) :
    gram (column r w n S ss) = (S^2)⁻¹ • overReal (arrive r w ss) := by
  rw [gram, arrive, ← Fin.sum_univ_eq_sum_range, overReal_sum, h]
  simp only [column, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, overReal_mul, overReal_tr, ← sq, inv_pow, Finset.smul_sum]

theorem column_push {ss : Slices} (h : ss.length = n) (r w : ℕ)
    (S D : ℝ) (p : List ℕ) :
    push (column r w n S ss) (diagonal (prob r D p)) =
      (S^2*D)⁻¹ • overReal (depart r w p ss) := by
  rw [push, depart, ← Fin.sum_univ_eq_sum_range, overReal_sum, h, prob_scaled]
  simp only [column, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, overReal_mul, overReal_tr, Finset.smul_sum, Matrix.mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ring

def diagError (A : Rect r r) (N : ℕ) (p : Fin r → ℕ) : Rect r r :=
  A - diagonal fun i => ((N * p i : ℕ) : ℤ)

theorem diagError_entry (A : Rect r r) (N : ℕ) (p : Fin r → ℕ) (i j : Fin r) :
    (diagError A N p i j : ℝ) =
      overReal A i j - if i = j then (N:ℝ) * p i else 0 := by
  by_cases h : i = j <;> simp [diagError,overReal,h]

theorem error_gram (A : Rect r r) {S : ℕ} (hs : 0 < S) (i j : Fin r) :
    (((S:ℝ)^2)⁻¹ • overReal A - (1 : Mat (Fin r))) i j =
      (diagError A (S^2) (fun _ => 1) i j : ℝ) / (S:ℝ)^2 := by
  rw [diagError_entry, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp
    field_simp
  · simp [h, div_eq_mul_inv, mul_comm]

theorem error_push (A : Rect r r) {S D : ℕ} (hs : 0 < S) (hd : 0 < D)
    (p : List ℕ) (i j : Fin r) :
    ((((S:ℝ)^2 * D)⁻¹ • overReal A) - diagonal (prob r D p)) i j =
      (diagError A (S^2) (fun i => p[i.val]?.getD 0) i j : ℝ) / ((S:ℝ)^2 * D) := by
  rw [diagError_entry, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [prob]
    field_simp
  · simp [h, div_eq_mul_inv, mul_comm]

end Strip

end SquareBand
