module

public import XXZ.MeshObstruction
public import XXZ.NetworkStrong

/-!
# Oscillation control at a single finite penalty
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}

def Control (d : Regime U p) (J : Marks d κ) (a : ℝ) :=
  ∀ (V : κ → ℝ) (C : ℝ), Network.Bounded d J V C →
    ∀ i j, (V i - V j)^2 ≤ a*C

theorem three (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem Control.energy (hc : Control d J a)
    (h : Prepared d) (hm : 0 < magnetization p) (V : κ → ℝ) (i j : κ) :
    (V i - V j)^2 ≤ 3*(2+a)*Network.energy d J zero_lt_one V := by
  let v := Network.smooth d J zero_lt_one V
  have hv : Network.Bounded d J v (Network.energy d J zero_lt_one V) :=
    (induced h hm J (uniform zero_lt_one) (1 • V)).weaken (smooth_cost ..)
  have h₁ (i : κ) : (V i-v i)^2 ≤ Network.energy d J zero_lt_one V := by
    simpa only [one_mul] using smooth_error h hm J zero_lt_one V i
  have ht := three (V i-v i) (v i-v j) (v j-V j)
  rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_sq_comm (v j) (V j)] at ht
  linarith only [ht,h₁ i,h₁ j,hc v _ hv i j]

theorem Control.bound {J : Marks d (Grid N)} (hc : Control d J a)
    (h : Prepared d) (hm : 0 < magnetization p) (ha : 0 ≤ a)
    {V W : Grid N → ℝ} (hv : Network.Bounded d J V 2) (hw : Network.Bounded d J W 2)
    (hd : ∀ i j, width i j ^ 2 ≤ (C*N)^2 * ((V i - V j)^2 + (W i - W j)^2))
    (hn : 0 < n) (hl : 2*2^n+1 ≤ N) : (n:ℝ) ≤ 24*(3*(2+a))*(4*C^2) := by
  let w := Network.weight d J zero_lt_one
  have hw₀ (i j) : 0 ≤ w i j := Network.weight_pos h hm J zero_lt_one i j
  have cost_eq (v : Grid N → ℝ) : Network.energy d J zero_lt_one v = expense w v :=
    graph h hm _ _ _
  apply obstruction hw₀ (by positivity : 0 ≤ 3*(2+a)) _ _ hn hl
  · simpa only [cost_eq] using hc.energy h hm
  have hu : size w ≤ (C*N)^2 * (expense w V + expense w W) := by
    simp only [size,expense,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_add,mul_left_comm ((C*N)^2)]
    exact mul_le_mul_of_nonneg_left (hd i j) (hw₀ ..)
  rw [← cost_eq,← cost_eq] at hu
  have h₁ := add_le_add (hv.energy_le zero_lt_one) (hw.energy_le zero_lt_one)
  linarith only [hu,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (C*N))]

end XY.Square.Mesh
