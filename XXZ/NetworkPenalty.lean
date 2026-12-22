module

public import XXZ.NetworkCost

/-!
# Penalized potentials and their energy error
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

omit [Fintype κ] in
theorem uniform (ht : 0 < t) : Interior (fun _ : κ => t) := fun _ => ht

def smooth (d : Regime U p) (J : Marks d κ) (ht : 0 < t) (V : κ → ℝ) :=
  response d J (uniform ht) (t • V)

def energy (d : Regime U p) (J : Marks d κ) (ht : 0 < t) (V : κ → ℝ) :=
  (∑ i, t * (V i)^2) - form d J (uniform ht) (t • V)

theorem Bounded.energy_le (h : Bounded d J V C) (ht : 0 < t) :
    energy d J ht V ≤ C := by
  have he : reward (fun _ => t) (t • V) V = ∑ i, t * (V i)^2 :=
    sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
  have hh := h (uniform ht) (t • V)
  rw [he] at hh
  exact sub_le_iff_le_add'.mpr hh

theorem split_energy (d : Regime U p) (J : Marks d κ) (ht : 0 < t) (V : κ → ℝ) :
    energy d J ht V = cost d J (uniform ht) (t • V) +
      ∑ i, t * (V i - smooth d J ht V i)^2 := by
  simp only [energy,cost,form,smooth,response,Pi.smul_apply,smul_eq_mul,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem smooth_cost (d : Regime U p) (J : Marks d κ) (ht : 0 < t) (V : κ → ℝ) :
    cost d J (uniform ht) (t • V) ≤ energy d J ht V := by
  rw [split_energy]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem smooth_error (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (ht : 0 < t) (V : κ → ℝ) (i : κ) :
    t * (V i - smooth d J ht V i)^2 ≤ energy d J ht V := by
  rw [split_energy]
  exact le_add_of_nonneg_of_le (cost_nonneg h hm _ _ _)
    (single_le_sum (f:=fun i => t * (V i - smooth d J ht V i)^2) (fun _ _ => by positivity) (mem_univ i))

theorem of_energy (h : Prepared d) (hm : 0 < magnetization p)
    (hv : ∀ t : ℝ, ∀ ht : 0 < t, energy d J ht V ≤ C) :
    Bounded d J V C := by
  let S := fun t : ℝ => if ht : 0 < t then smooth d J ht V else V
  have lim (i : κ) : Tendsto (fun t => S t i) atTop (𝓝 (V i)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop (C / ε^2),eventually_gt_atTop 0] with t h₁ ht
    rw [Real.dist_eq,abs_sub_comm,show S t = smooth d J ht V by simp [S,ht]]
    apply lt_of_not_ge
    intro hn
    have hh := (smooth_error h hm J ht V i).trans (hv t ht)
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hn 2) ht.le
    rw [sq_abs] at he
    exact ((div_lt_iff₀ (by positivity)).mp h₁).not_ge (he.trans hh)
  intro X hX Y
  have hh : Tendsto (fun t => reward X Y (S t)) atTop (𝓝 (reward X Y V)) :=
    tendsto_finsetSum _ fun i _ => ((lim i).const_mul _).sub (((lim i).pow 2).const_mul _)
  apply le_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [show S t = smooth d J ht V by simp [S,ht]]
  exact ((induced h hm J (uniform ht) (t • V)).weaken
    ((smooth_cost d J ht V).trans (hv t ht))) hX Y

end XY.Square.Network
