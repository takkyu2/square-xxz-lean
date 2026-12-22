module

public import XXZ.MeshTent

/-!
# A discrete logarithm with a summed square bound linear in the scale count
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

def logTent (n : ℕ) (z i : Grid N) := ∑ k ∈ range n, tent k z i

theorem log_center (n : ℕ) (z : Grid N) : logTent n z z = n := by
  simp [logTent,tent_center]

theorem log_far (h : 2^n ≤ steps i z) : logTent n z i = 0 := by
  exact sum_eq_zero fun _ hk => tent_far
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hk).le).trans h)

theorem log_abs (n : ℕ) (i j : Grid N) :
    ∑ z, |logTent n z i - logTent n z j| ≤ 8 * width i j * 2^n := by
  induction n with
  | zero => simp [logTent,nonneg]
  | succ n ih =>
    have hh (z) : |logTent (n+1) z i - logTent (n+1) z j| ≤
        |logTent n z i - logTent n z j| + |tent n z i - tent n z j| := by
      simp only [logTent,sum_range_succ,add_sub_add_comm]
      exact abs_add_le ..
    apply (sum_le_sum (fun z _ => hh z)).trans
    rw [sum_add_distrib,pow_succ]
    linarith only [ih,tent_sum n i j]

theorem sq_step (h : |b| ≤ c) :
    (a+b)^2 ≤ a^2 + (2*|a|+|b|)*c := by
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*|a|+|b| by positivity)
  have hu := le_abs_self (a*b)
  rw [abs_mul] at hu
  nlinarith only [hh,hu,sq_abs b]

theorem log_square (n : ℕ) (i j : Grid N) :
    ∑ z, (logTent n z i - logTent n z j)^2 ≤ 24 * n * width i j ^ 2 := by
  induction n with
  | zero => simp [logTent]
  | succ n ih =>
    have hh (z) : (logTent (n+1) z i - logTent (n+1) z j)^2 ≤
        (logTent n z i - logTent n z j)^2 +
          (2*|logTent n z i - logTent n z j| + |tent n z i - tent n z j|) *
            (width i j / 2^n) := by
      simp only [logTent,sum_range_succ,add_sub_add_comm]
      exact sq_step (tent_change ..)
    apply (sum_le_sum (fun z _ => hh z)).trans
    rw [sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum,Nat.cast_succ]
    apply (add_le_add ih (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (log_abs n i j) (by norm_num : (0:ℝ) ≤ 2))
        (tent_sum n i j)) (div_nonneg (nonneg i j) (by positivity)))).trans
    exact le_of_eq (by field_simp; ring)

end XY.Square.Mesh
