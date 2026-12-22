module

public import XXZ.Sheet.Bath.Pair

/-!
# Uniform estimates for end terms

The absolute row and column sums control the real quadratic form even
for a nonsymmetric matrix. Tensoring with spectators preserves the bound.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix Reflection
open scoped Kronecker

variable {ι X Y : Type} [Fintype ι] [Fintype X] [Fintype Y]

def SizeBound (M : Mat X) (c : ℝ) : Prop :=
  (∀ x, ∑ y, |M x y| ≤ c) ∧ (∀ y, ∑ x, |M x y| ≤ c)

def totalSize (M : Mat X) := ∑ x, ∑ y, |M x y|

theorem size_total (M : Mat X) : SizeBound M (totalSize M) := by
  constructor
  · intro x
    exact single_le_sum (f := fun i => ∑ j, |M i j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
  · intro y
    exact sum_le_sum fun x _ => single_le_sum (f := fun j => |M x j|)
      (fun _ _ => abs_nonneg _) (mem_univ y)

theorem size_one (X : Type) [Fintype X] [DecidableEq X] : SizeBound (1 : Mat X) 1 := by
  constructor <;> intro x <;> simp [Matrix.one_apply, apply_ite abs]

namespace SizeBound

variable {A : Mat X} {B : Mat Y} {a b : ℝ}

theorem neg (h : SizeBound A a) : SizeBound (-A) a := by
  simpa only [SizeBound, Matrix.neg_apply, abs_neg] using h

theorem transpose (h : SizeBound A a) : SizeBound Aᵀ a := ⟨h.2,h.1⟩

theorem tensor (h : SizeBound A a) (g : SizeBound B b) (ha : 0 ≤ a) :
    SizeBound (A ⊗ₖ B) (a*b) := by
  constructor
  · rintro ⟨x,y⟩
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (h.1 x) (g.1 y) (sum_nonneg fun _ _ => abs_nonneg _) ha
  · rintro ⟨x,y⟩
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (h.2 x) (g.2 y) (sum_nonneg fun _ _ => abs_nonneg _) ha

theorem scale (h : SizeBound A a) (c : ℝ) : SizeBound (c • A) (|c| * a) := by
  unfold SizeBound
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  exact ⟨fun _ => mul_le_mul_of_nonneg_left (h.1 _) (abs_nonneg _),
    fun _ => mul_le_mul_of_nonneg_left (h.2 _) (abs_nonneg _)⟩

theorem mono (h : SizeBound A a) (ha : a ≤ b) : SizeBound A b :=
  ⟨fun i => (h.1 i).trans ha,fun i => (h.2 i).trans ha⟩

theorem quadratic (h : SizeBound A a) (u : X → ℝ) : u ⬝ᵥ (A *ᵥ u) ≤ a * (u ⬝ᵥ u) := by
  have row (M : Mat X) (hm : ∀ x, ∑ y, |M x y| ≤ a) :
      ∑ x, ∑ y, |M x y| * u x ^ 2 ≤ a * (u ⬝ᵥ u) := by
    rw [dotProduct,Finset.mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← Finset.sum_mul,← sq]
      exact mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _)
  have hrow := row A h.1
  have hcol := row Aᵀ h.2
  rw [sum_comm] at hcol
  have ht : 2 * (u ⬝ᵥ (A *ᵥ u)) ≤
      (∑ x, ∑ y, |A x y| * u x ^ 2) + (∑ y, ∑ x, |Aᵀ x y| * u x ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [transpose_apply]
    rcases le_total 0 (A x y) with hp|hp
    · rw [abs_of_nonneg hp]
      nlinarith [mul_nonneg hp (sq_nonneg (u x - u y))]
    · rw [abs_of_nonpos hp]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg (u x + u y))]
  linarith

theorem lower (h : SizeBound A a) : Rayleigh A (-a) := by
  intro u
  have ht := h.neg.quadratic u
  rw [neg_mulVec, dotProduct_neg] at ht
  linarith

end SizeBound

end SquareBand.Bath
