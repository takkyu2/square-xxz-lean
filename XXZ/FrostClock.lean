module

public import XXZ.FrostDegree

/-!
# Moment bound for temporal differences with arbitrary inhomogeneous coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem clock_cap (ho : 2 ∣ L+3) (ht : 0 ≤ t) (K : ℝ) (b : Site L → ℝ)
    (hb : ∀ x, |b x| ≤ 1/4) :
    Cap t K 0 (field ho b) (32*t * ∑ x, (b x)^2) := by
  have hc (e : Edge L) : charge b e ≤ 1 := by
    unfold charge; linarith [hb e.1,hb (tip e)]
  intro v hv
  refine (temporal ht K (charge b) hc (field_change ho b) v hv).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (cost_sum b) ht]

variable [NeZero n]

def clock (ho : 2 ∣ L+3) (b : Fin n → Site L → ℝ) (v : Crown.Film L n) :=
  ∑ i, ∑ x, b i x * (reading ho x (v i) - reading ho x (v (i+1)))

theorem clock_moment (ho : 2 ∣ L+3) (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (b : Fin n → Site L → ℝ) (h : ∀ i x, |b i x| ≤ 1/4) :
    ∑ v, Facet.cycle t K β v * Real.exp (clock ho b v) ≤
      Crown.moment t K 0 (n*β) L * Real.exp (volume L + β * (32*t * ∑ i, ∑ x, (b i x)^2)) := by
  have he := tilted_sum ht hk hb (fun _ : Fin n => 0) (fun i => field ho (b i))
    (fun i => 32*t * ∑ x, (b i x)^2) (fun i => (clock_cap ho ht.le K _ (h i)).exact hb)
  simpa only [amount,clock,Pi.zero_apply,mul_zero,zero_add,field,mul_sub,sum_sub_distrib,
    ← Finset.mul_sum] using he

end XY.Square.Frost
