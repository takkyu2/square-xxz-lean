module

public import XXZ.MeshLog

/-!
# A two-dimensional obstruction for positive networks with bounded oscillation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

def expense (w : Grid N → Grid N → ℝ) (v : Grid N → ℝ) :=
  ∑ i, ∑ j, w i j * (v i - v j)^2

def size (w : Grid N → Grid N → ℝ) := ∑ i, ∑ j, w i j * width i j ^ 2

theorem log_cost {w : Grid N → Grid N → ℝ} (hw : ∀ i j, 0 ≤ w i j) (n : ℕ) :
    ∑ z, expense w (logTent n z) ≤ 24 * n * size w := by
  unfold expense size
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (log_square n i j) (hw i j)

theorem obstruction {w : Grid N → Grid N → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hb : 0 ≤ b) (h : ∀ (v : Grid N → ℝ) i j, (v i - v j)^2 ≤ b * expense w v)
    (hu : size w ≤ C * (N:ℝ)^2) (hn : 0 < n) (hl : 2*2^n+1 ≤ N) :
    (n:ℝ) ≤ 24*b*C := by
  have hh (z : Grid N) : (n:ℝ)^2 ≤ b * expense w (logTent n z) := by
    obtain ⟨j,hj⟩ := distant hl z
    have hd : 2^n ≤ steps j z := by
      simpa only [steps,Nat.dist_comm j.1.val z.1.val,Nat.dist_comm j.2.val z.2.val] using hj
    simpa only [log_center,log_far hd,sub_zero] using h (logTent n z) z j
  have he := sum_le_sum (s:=univ) fun z _ => hh z
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,← mul_sum] at he
  push_cast at he
  have h₁ := (log_cost hw n).trans
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ (24:ℝ)*n by positivity))
  have h₂ := he.trans (mul_le_mul_of_nonneg_left h₁ hb)
  have hN : 0 < N := by omega
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2*n by positivity)
  linarith only [h₂]

end XY.Square.Mesh
