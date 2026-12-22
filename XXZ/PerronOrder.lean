module

public import Mathlib

/-!
# Entrywise comparison of real transfer matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Perron

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] {A B C D P Q : Matrix I I ℝ} {v w l r u : I → ℝ}
  {a b c d e h s t ε δ x y : ℝ} {i j : I} {m n : ℕ}

def NN (A : Matrix I I ℝ) := ∀ i j, 0 ≤ A i j
def Below (A B : Matrix I I ℝ) := ∀ i j, A i j ≤ B i j

def Positive (A : Matrix I I ℝ) := ∀ i j, 0 < A i j
def Full (v : I → ℝ) := ∀ i, 0 < v i

omit [Fintype I] in
theorem Positive.nn (h : Positive A) : NN A := fun i j => (h i j).le

omit [Fintype I] in
theorem Full.nn (h : Full v) : 0 ≤ v := fun i => (h i).le

theorem pos_products (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ v ⬝ᵥ w :=
  sum_nonneg fun i _ => mul_nonneg (hv i) (hw i)

theorem dot_gt (hv : Full v) (hw : 0 ≤ w) (h : w ≠ 0) : 0 < v ⬝ᵥ w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun i _ => mul_nonneg (hv i).le (hw i))
    ⟨i,mem_univ _,mul_pos (hv i) ((hw i).lt_of_ne hi.symm)⟩

theorem dot_incr (hv : 0 ≤ v) (hw : w ≤ u) : v ⬝ᵥ w ≤ v ⬝ᵥ u :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hv i)

theorem col_nn (ha : NN A) (hv : 0 ≤ v) : 0 ≤ A *ᵥ v :=
  fun i => pos_products (ha i) hv

theorem row_nn (ha : NN A) (hv : 0 ≤ v) : 0 ≤ v ᵥ* A :=
  fun i => pos_products hv (fun j => ha j i)

theorem col_pos (ha : Positive A) (hv : 0 ≤ v) (hne : v ≠ 0) : Full (A *ᵥ v) :=
  fun i => dot_gt (ha i) hv hne

theorem times_nn (ha : NN A) (hb : NN B) : NN (A*B) :=
  fun i j => pos_products (ha i) (fun k => hb k j)

theorem col_le (ha : NN A) (hv : v ≤ w) : A *ᵥ v ≤ A *ᵥ w :=
  fun i => dot_incr (ha i) hv

theorem op_le (ha : Below A B) (hv : 0 ≤ v) : A *ᵥ v ≤ B *ᵥ v :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha i j) (hv j)

variable [DecidableEq I]

omit [Fintype I] in
theorem eye : NN (1 : Matrix I I ℝ) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> norm_num

theorem power_nn (ha : NN A) (n : ℕ) : NN (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact eye
  | succ n ih => rw [pow_succ]; exact times_nn ih ha

end XY.Square.Perron
