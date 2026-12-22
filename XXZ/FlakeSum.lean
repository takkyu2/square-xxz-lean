module

public import XXZ.FlakeChain

/-!
# A bound on the cumulative error independent of the number of scales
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

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

theorem decay_sum (l : ℕ) : (∑ i ∈ range l, decay i) = 4*(1-decay l) := by
  induction l with
  | zero => simp [decay]
  | succ l ih =>
    rw [sum_range_succ,ih]
    simp only [decay,pow_succ]
    ring

theorem decay_both (l : ℕ) : (∑ i ∈ range l, decay (l-i)) ≤ 4 := by
  have hh : (∑ i ∈ range l, decay (l-i)) ≤ ∑ i ∈ range l, decay i := by
    conv_rhs => rw [← sum_range_reflect]
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [decay_sum] at hh
  linarith [decay_pos l]

theorem tol_sum (he : 0 < ε) (l : ℕ) :
    4*ε + 2*tol ε l 0 + (∑ k ∈ range l, 2*tol ε l k) + 2*tol ε l l ≤ 28*ε := by
  have hh : (∑ k ∈ range l, 2*tol ε l k) ≤ 16*ε := by
    simp only [tol,← Finset.mul_sum,sum_add_distrib,decay_sum]
    have hu : 4*(1-decay l) + (∑ i ∈ range l, decay (l-i)) ≤ 8 := by
      linarith [decay_both l,decay_pos l]
    linear_combination 2*ε*hu
  linarith [tol_cap he 0 l,tol_cap he l l]

end XY.Square.Sleet
