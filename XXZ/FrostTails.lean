module

public import XXZ.FrostLaplace

/-!
# Exponential concentration of one sliding-window observable, before removing the time mesh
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

variable {r y : ℝ}

theorem upper_tail (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (he : 0 < ε) (ho : 2 ∣ L+3)
    (hc : Cap t K (probe ho R r y) 0 (volume L * (|y| * ε))) (hy : 0 < |y|)
    (hl : 1 ≤ β * (|y| * ε)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P : Crown.Film L n → Prop,
      (∀ v, P v → 4 * (|y| * ε) ≤ y * (meanSq ho R v - r^2)) →
      Facet.event (law t K β n) P ≤ Crown.moment t K 0 β L *
        Real.exp (-(β*volume L * (|y| * ε))) := by
  filter_upwards [laplace ht hk hb he ho hc hy] with m hm
  intro _ P hP
  have hp := volume_pos L
  have hw : ∀ v : Crown.Film L m, 0 ≤ law t K β m v :=
    Facet.cycle_nn ht hk (dtpos hb m).le
  have hz : 0 ≤ Crown.moment t K 0 β L := by
    rw [← zero_sum ht hk hb L m]
    exact sum_nonneg (fun v _ => hw v)
  have hm' := Facet.event_test hw P (fun v => β * volume L * (y * (meanSq ho R v - r^2)))
    (fun v h => mul_le_mul_of_nonneg_left (hP v h) (mul_nonneg hb.le hp.le))
  refine hm'.trans ((mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hz
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

end XY.Square.Frost
