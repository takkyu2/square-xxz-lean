module

public import XXZ.TrailCount

/-!
# A summable bound on the weights of connected sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

def tax (J : Type) [Fintype J] := 2+Real.log (alphabet J)
def long (g : I → J → I) (m : ℕ) :=
  (univ : Finset (Finset I)).filter fun A => Animal g A ∧ m ≤ A.card

theorem alphabet_pos (J : Type) [Fintype J] : 0 < (alphabet J:ℝ) := by
  unfold alphabet
  positivity

theorem tax_eq (J : Type) [Fintype J] (k : ℕ) :
    (alphabet J:ℝ)^k * Real.exp (-(tax J*k)) = Real.exp (-2*(k:ℝ)) := by
  rw [← Real.exp_log (alphabet_pos J),← Real.exp_nat_mul,← Real.exp_add]
  unfold tax
  congr 1
  ring

theorem animal_cost (g : I → J → I) (k : ℕ) :
    ∑ A ∈ animalList g k, Real.exp (-(tax J*A.card)) ≤
      Fintype.card I * Real.exp (-2*(k:ℝ)) := by
  have hh (A : Finset I) (ha : A ∈ animalList g k) :
      Real.exp (-(tax J*A.card)) = Real.exp (-(tax J*k)) := by rw [(mem_filter.mp ha).2.2]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,← tax_eq J k,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast animal_count g k

theorem scalar_cost (m n : ℕ) :
    ∑ k ∈ range n, (if m ≤ k then Real.exp (-2*(k:ℝ)) else 0) ≤
      2 * Real.exp (-(m:ℝ)) := by
  have hv (k : ℕ) : (if m ≤ k then Real.exp (-2*(k:ℝ)) else 0) ≤
      Real.exp (-(m:ℝ)) * (1/2:ℝ)^k := by
    split
    · rename_i hk
      have he : Real.exp (-1) ≤ (1/2:ℝ) := by
        rw [Real.exp_neg,one_div]
        gcongr
        linarith [Real.add_one_le_exp 1]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.exp_pos _).le he k) (Real.exp_pos _).le)
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      linarith [(Nat.cast_le (α:=ℝ)).mpr hk]
    positivity
  refine (sum_le_sum (fun i _ => hv i)).trans ?_
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg,div_div_eq_mul_div,div_one]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

end XY.Square.Tracks
