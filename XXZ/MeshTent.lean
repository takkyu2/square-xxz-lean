module

public import XXZ.MeshGrid

/-!
# Differences of a tent at dyadic radius
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

def tent (k : ℕ) (z i : Grid N) := max 0 (1 - width i z / 2^k)

theorem tent_center (k : ℕ) (z : Grid N) : tent k z z = 1 := by simp [tent,self]

theorem tent_far (h : 2^k ≤ steps i z) : tent k z i = 0 := by
  apply max_eq_left
  rw [sub_nonpos,le_div_iff₀ (by positivity),one_mul,width]
  exact_mod_cast h

theorem tent_change (k : ℕ) (i j z : Grid N) :
    |tent k z i - tent k z j| ≤ width i j / 2^k := by
  have hu (x y : Grid N) : tent k z x ≤ width x y / 2^k + tent k z y := by
    unfold tent
    apply max_le
    · exact add_nonneg (div_nonneg (nonneg ..) (by positivity)) (le_max_left ..)
    apply le_trans _ (add_le_add_right (le_max_right ..) _)
    have h := div_le_div_of_nonneg_right (triangle y x z) (show 0 ≤ (2:ℝ)^k by positivity)
    rw [symmetric y x,add_div] at h
    linarith
  have hh := hu j i
  rw [symmetric j i] at hh
  exact abs_sub_le_iff.mpr ⟨by linarith [hu i j],by linarith⟩

def support (i j : Grid N) (k : ℕ) := neighbors i (2^k) ∪ neighbors j (2^k)

theorem support_count (i j : Grid N) (k : ℕ) :
    ((support i j k).card:ℝ) ≤ 8*((2:ℝ)^k)^2 := by
  have hh := (card_union_le (neighbors i (2^k)) (neighbors j (2^k))).trans
    (Nat.add_le_add (count ..) (count ..))
  unfold support
  rw [show 8*((2:ℝ)^k)^2 = 4*(2^k)^2 + 4*(2^k)^2 by ring]
  exact_mod_cast hh

theorem tent_sum (k : ℕ) (i j : Grid N) :
    ∑ z, |tent k z i - tent k z j| ≤ 8 * width i j * 2^k := by
  have he : ∑ z, |tent k z i - tent k z j| =
      ∑ z ∈ support i j k, |tent k z i - tent k z j| := by
    symm
    apply sum_subset (subset_univ _)
    intro z _ hz
    simp only [support,mem_union,neighbors,mem_filter,mem_univ,true_and,not_or,not_lt] at hz
    rw [tent_far hz.1,tent_far hz.2,sub_self,abs_zero]
  rw [he]
  apply (sum_le_sum (fun z _ => tent_change k i j z)).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (support_count i j k)
    (div_nonneg (nonneg i j) (by positivity)))
  exact le_of_eq (by field_simp)

end XY.Square.Mesh
