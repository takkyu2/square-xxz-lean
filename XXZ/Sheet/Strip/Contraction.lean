module

public import XXZ.Sheet.Strip.Height
public import XXZ.Sheet.Reflection.Rows

/-!
# Contractivity of a rectangular auxiliary map

The number of rows is specified independently of the input list.
The proof checks the length, the sum of the individual Gram matrices, the
absolute row bounds and all carry bounds.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset

variable {w b n m S : ℕ} {x g : List ℕ}

def liftInt {m n : ℕ} (A : Rect m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (A i j : ℝ)

def realRect (m n w S : ℕ) (x : List ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  (S:ℝ)⁻¹ • liftInt (matrix m n w x)

theorem liftInt_mul {k : ℕ} (A : Rect m k) (B : Rect k n) :
    liftInt (A*B) = liftInt A * liftInt B := by
  ext i j
  simp [liftInt, Matrix.mul_apply]

theorem liftInt_transpose (A : Rect m n) :
    liftInt Aᵀ = (liftInt A)ᴴ := by
  ext i j
  simp [liftInt]

theorem realRect_gram (hl : x.length = m) (n w S : ℕ) :
    (realRect m n w S x)ᴴ * realRect m n w S x =
      ((S:ℝ)^2)⁻¹ • liftInt (columnGram n w x) := by
  subst m
  rw [realRect,columnGram,liftInt_mul,liftInt_transpose,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow]

theorem Matches.row (h : Matches n w b x g) (hw : 0 < w) (hb : 0 < b)
    (hc : (n:ℤ) * (x.length * ((offset w : ℤ) * offset w)) < 2^b-1)
    (hu : within b b n ((S:ℤ)^2) g = true) (i : Fin n) :
    ∑ j, |columnGram n w x i j| ≤ (S:ℤ)^2 := by
  rw [← h.equal]
  exact within_bound hb h.length (by rw [h.equal]; exact columnGram_bound hw x) hc hu i

theorem Matches.contraction (h : Matches n w b x g) (hw : 0 < w) (hb : 0 < b)
    (hs : 0 < S) (hl : x.length = m)
    (hc : (n:ℤ) * (x.length * ((offset w : ℤ) * offset w)) < 2^b-1)
    (hu : within b b n ((S:ℤ)^2) g = true) :
    (1 - (realRect m n w S x)ᴴ * realRect m n w S x).PosSemidef := by
  have hh := (posSemidef_conjTranspose_mul_self (realRect m n w S x)).isHermitian
  have hr (i : Fin n) : ∑ j, |((realRect m n w S x)ᴴ * realRect m n w S x) i j| ≤ 1 := by
    have hi : ∑ j, |(columnGram n w x i j : ℝ)| ≤ (S:ℝ)^2 := by
      exact_mod_cast h.row hw hb hc hu i
    rw [realRect_gram hl]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_pow,
      abs_of_nonneg (show (0:ℝ) ≤ S by positivity), ← Finset.mul_sum, liftInt, Matrix.of_apply]
    rw [inv_mul_le_iff₀ (by positivity : 0 < (S:ℝ)^2), mul_one]
    exact hi
  simpa using Reflection.row_upper hh hr

end Strip.Lanes

end SquareBand
