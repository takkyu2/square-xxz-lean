module

public import XXZ.FrostTilt

/-!
# The exact discrete-time Laplace transform of the empirical local detector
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

variable {r y : ℝ} [NeZero n]

def meanSq (ho : 2 ∣ L+3) (R : ℕ) (v : Crown.Film L n) :=
  dt n * (∑ i, slabSum ho (square R) (v i)) / volume L

theorem average_probe (ho : 2 ∣ L+3) (R : ℕ) (v : Crown.Film L n) (β r y : ℝ) :
    dt n * β * ∑ i, probe ho R r y (v i) =
      β*volume L * (y * (meanSq ho R v - r^2)) := by
  simp only [probe,← Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    meanSq]
  have h : dt n * n = 1 := inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)
  have hh := volume_pos L
  field_simp
  linear_combination -(β * volume L * y * r^2) * h

theorem laplace (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (he : 0 < ε) (ho : 2 ∣ L+3)
    (hc : Cap t K (probe ho R r y) 0 (volume L * (|y| * ε))) (hy : 0 < |y|) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∑ v : Crown.Film L n, law t K β n v *
        Real.exp (β*volume L * (y * (meanSq ho R v - r^2))) ≤
      Crown.moment t K 0 β L * Real.exp (volume L + 2*β*volume L * (|y| * ε)) := by
  have hp := volume_pos L
  filter_upwards [joint ht hk hb (show 0 < volume L * (|y| * ε) by positivity)
    (fun _ : Unit => probe ho R r y) (fun _ => volume L * (|y| * ε)) (fun _ => hc)] with m hh
  intro _
  have h := hh (fun _ => ())
  have hn : dt m * β * (m * (volume L * (|y| * ε))) =
      β * (volume L * (|y| * ε)) := by rw [← mul_assoc,mul_comm _ (m:ℝ),time_total]
  simp only [average_probe,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hn] at h
  convert h using 3
  ring

end XY.Square.Frost
