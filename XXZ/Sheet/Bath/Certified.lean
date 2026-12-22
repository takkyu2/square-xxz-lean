module

public import XXZ.Sheet.Bath.Norm

/-!
# From compressed auxiliary data to certified ports

A rounded boundary matrix is used only for its row bound. An entrywise
error of 1/M raises the true row bound by at most one when the small
matrix dimension is at most M. Positivity uses the exact boundary.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix Reflection

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

structure Certified (K A : Mat X) : Prop where
  hermitian : K.IsHermitian
  pairPSD : (pair K A).PosSemidef
  sizeK : NormBound K 45
  sizeA : NormBound A 22

omit [DecidableEq X] in
theorem size_signed {A : Mat X} {c : ℝ} (ha : Aᴴ = A ∨ Aᴴ = -A)
    (h : ∀ i, ∑ j, |A i j| ≤ c) : SizeBound A c := by
  refine ⟨h,fun j => ?_⟩
  have he (i : X) : |A i j| = |A j i| := by
    rcases ha with ha|ha
    · simpa using congrArg (fun M => |M j i|) ha
    · simpa using congrArg (fun M => |M j i|) ha
  simpa only [he] using h j

omit [DecidableEq X] in
theorem rounded_rows {A B : Mat X} {M c : ℝ} (hm : 0 < M) (hx : Fintype.card X ≤ M)
    (h : ∀ i, ∑ j, |B i j| ≤ c) (he : ∀ i j, |A i j - B i j| ≤ 1 / M) (i : X) :
    ∑ j, |A i j| ≤ c + 1 := by
  have ht : ∀ j, |A i j| ≤ |B i j| + 1 / M := by
    intro j
    linarith [abs_sub_abs_le_abs_sub (A i j) (B i j),he i j]
  apply (sum_le_sum (s := univ) (fun j _ => ht j)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact add_le_add (h i) ((div_le_one hm).mpr hx)

theorem certified (C Kbar : Mat Y) {w : Y → ℝ} (hw : ∀ i, 0 < w i)
    (hc : Cᴴ = C ∨ Cᴴ = -C) (U : Matrix X Y ℝ) (hu : (1 - Uᴴ * U).PosSemidef)
    (hC : ∀ i, ∑ j, |C i j| ≤ 22) (hK : ∀ i, ∑ j, |Kbar i j| ≤ 44)
    {M : ℝ} (hm : 0 < M) (hy : Fintype.card Y ≤ M)
    (he : ∀ i j, |boundary C w i j - Kbar i j| ≤ 1 / M) :
    Certified (U * boundary C w * Uᴴ) (U * C * Uᴴ) := by
  have hk := boundary_hermitian C hw
  have h₁ : SizeBound (boundary C w) 45 := by
    apply size_signed (Or.inl hk.eq)
    intro i
    exact (rounded_rows hm hy hK he i).trans (by norm_num)
  refine ⟨?_,boundary_positive C hw hc U hu,
    (h₁.norm (by norm_num)).compress U hu,((size_signed hc hC).norm (by norm_num)).compress U hu⟩
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hk.eq,Matrix.mul_assoc]

end SquareBand.Bath
