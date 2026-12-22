module

public import XXZ.NetworkPenalty

/-!
# A positive balanced transition kernel at each strength
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

def spike (j : κ) := fun i => if i = j then (1:ℝ) else 0

theorem expand (V : κ → ℝ) : ∑ j, V j • spike j = V := by
  ext i
  simp [spike,mul_ite]

def kernel (d : Regime U p) (J : Marks d κ) (ht : 0 < t) (i j : κ) :=
  smooth d J ht (spike j) i

theorem kernel_pos (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (ht : 0 < t) (i j : κ) : 0 ≤ kernel d J ht i j := by
  apply linear_pos d J hm (uniform ht) _ i (h.axis J hm (uniform ht) i)
  intro k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,spike]
  split <;> positivity

theorem kernel_apply (d : Regime U p) (J : Marks d κ)
    (ht : 0 < t) (V : κ → ℝ) (i : κ) :
    (∑ j, kernel d J ht i j * V j) = smooth d J ht V i := by
  simp only [kernel,smooth,response,map_smul,smul_eq_mul]
  conv => rhs; arg 2; arg 2; rw [← expand V]
  rw [map_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul]; ring

theorem kernel_row (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (ht : 0 < t) (i : κ) : ∑ j, kernel d J ht i j = 1 := by
  have hh := kernel_apply d J ht (fun _ => 1) i
  have he : (t • (fun _ : κ => (1:ℝ))) = (fun _ => t) := by ext; simp
  simpa only [mul_one,smooth,response,he,h.ward J hm (uniform ht)] using hh

theorem kernel_col (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (ht : 0 < t) (j : κ) : ∑ i, kernel d J ht i j = 1 := by
  apply mul_left_cancel₀ ht.ne'
  rw [mul_sum,mul_one]
  exact (column h hm J (uniform ht) (t • spike j)).trans (by simp [spike,mul_ite])

end XY.Square.Network
