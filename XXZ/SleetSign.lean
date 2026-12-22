module

public import XXZ.SleetCost

/-!
# The entropy of independent sign tests on disjoint blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

theorem charges (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) {F : (I → Bool) → X → ℝ}
    (h : ∀ i, Cost w Z a (F i)) (hx : ∀ x, ∃ i, g x = F i x) :
    Cost w Z (a + Fintype.card I) g := by
  calc
    (∑ x, w x * Real.exp (g x)) ≤ ∑ x, ∑ i, w x * Real.exp (F i x) := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨i,he⟩ := hx x
      rw [he]
      exact single_le_sum (fun j _ => mul_nonneg (hw x) (Real.exp_pos (F j x)).le) (mem_univ i)
    _ ≤ ∑ _ : I → Bool, Z * Real.exp a := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => h i
    _ ≤ Z * Real.exp (a + Fintype.card I) := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
        Real.exp_add,← mul_assoc Z,mul_comm _ (Z * _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      simpa only [Nat.cast_pow,Nat.cast_ofNat,← Real.exp_nat_mul,mul_one] using
        (pow_le_pow_left₀ (by norm_num) he (Fintype.card I))

def signed (d : I → Bool) (g : I → ℝ) := uniform (fun i => Facet.val (d i) * g i)

def spread (g : I → ℝ) := uniform (fun i => |g i|)

theorem max_sign (g : I → ℝ) : ∃ d, spread g = signed d g := by
  refine ⟨fun i => decide (0 ≤ g i),congrArg uniform ?_⟩
  funext i
  by_cases hi : 0 ≤ g i
  · simp [Facet.val,hi,abs_of_nonneg hi]
  simp [Facet.val,hi,abs_of_neg (not_le.mp hi)]

theorem spread_bound (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) {D : X → I → ℝ}
    (h : ∀ d, Cost w Z a (fun x => y * signed d (D x))) :
    Cost w Z (a + Fintype.card I) (fun x => y * spread (D x)) := by
  refine charges hw hz h fun x => ?_
  obtain ⟨d,he⟩ := max_sign (D x)
  exact ⟨d,congrArg (y * ·) he⟩

end XY.Square.Sleet
