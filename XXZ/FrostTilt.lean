module

public import XXZ.FrostWindow

/-!
# Two-sided finite-volume exponential tilts of the checkerboard detector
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

variable {κ r : ℝ}

def probe (ho : 2 ∣ L+3) (R : ℕ) (r y : ℝ) : Field (Site L) :=
  fun σ => y * (slabSum ho (square R) σ - volume L * r^2)

theorem probe_value (ho : 2 ∣ L+3) (hv : mass ψ = 1) (R : ℕ) (r y : ℝ) :
    (ev ψ (diag (probe ho R r y))).re =
      volume L * (y * (Cusp.detector R (averaged L ψ) - r^2)) := by
  rw [pointwise]
  have hh := slab_value ho hv R
  rw [pointwise] at hh
  simp only [probe,mul_left_comm (‖ψ _‖^2) y,mul_sub,sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hh,show (∑ σ, ‖ψ σ‖^2) = 1 from hv]
  ring

theorem tilt (h : Cusp.Base t κ r) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ K, Cusp.Band t κ δ K →
    ∀ᶠ L : ℕ in atTop, ∀ (ho : 2 ∣ L+3) (y : ℝ), |y| ≤ δ*(K-2*t) →
      Cap t K (probe ho R r y) 0 (volume L * (|y| * ε)) := by
  filter_upwards [Cusp.finite h he] with R hR
  obtain ⟨δ,hd,hu,hh⟩ := hR
  refine ⟨δ,hd,hu,fun K hk => ?_⟩
  filter_upwards [hh K hk] with L hL
  intro ho y hl ψ hv
  rw [drift,conjugate_zero,ev_add,Complex.add_re,probe_value ho hv]
  have hb := base_energy t K hv
  by_cases hp : Cusp.lag t K ψ ≤ δ*(K-2*t)
  · have hm := mul_le_mul_of_nonneg_left (hL ψ hv hp).le (abs_nonneg y)
    rw [← abs_mul] at hm
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hm) (volume_pos L).le)
      hb).trans_eq (add_comm ..)
  have hn := normed ho hv R
  have hz : |Cusp.detector R (averaged L ψ) - r^2| ≤ 1 := by
    have hr := h.low
    have hu := h.high
    exact abs_le.mpr ⟨by nlinarith [hn.1],by linarith [hn.2,sq_nonneg r]⟩
  have hm := mul_le_mul_of_nonneg_left hz (abs_nonneg y)
  rw [← abs_mul,mul_one] at hm
  have hy := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm.trans
    (hl.trans (not_le.mp hp).le))) (volume_pos L).le
  rw [Cusp.lag,averaged_energy,mul_add,mul_div_cancel₀ _ (volume_pos L).ne'] at hy
  rw [Crown.evolution_eq,ev_neg,Complex.neg_re,top]
  unfold energy at hy
  linarith only [hy,mul_nonneg (volume_pos L).le (mul_nonneg (abs_nonneg y) he.le)]

end XY.Square.Frost
