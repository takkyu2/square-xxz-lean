module

public import XXZ.TowerGain

/-!
# Homogeneous source comparison on unnormalized trials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
open Pin Pulse.Iso
variable {p : Parameters}

theorem normalized (hp : Zone p.1 p.2.1) (hs : 0 < s)
    (hg : Ground p.1 p.2.1 p.2.2 L ψ)
    (hb : rate (gen p L) (W 0) s ≤ a)
    (i : Site L) {u : Wave (Site L)} (hu : mass u = 1) :
    2 * (ev u (ladder i false)).re ≤ a * mass u +
      (ev u (gapOp p.1 p.2.1 p.2.2 0 (energy p.1 p.2.1 p.2.2 L ψ) L)).re / s := by
  have he : bottom p L = energy p.1 p.2.1 p.2.2 L ψ :=
    le_antisymm ((ground p L).2 _ hg.1) (hg.2 _ (ground p L).1)
  have hx := point_rate hp hs hu i
  rw [he,rate_site hp hs i 0,← neg_sub,neg_div] at hx
  rw [gap_zero_field,ev_shifted,hu,mul_one,mul_one]
  linarith only [hb,hx,Complex.re_le_norm (ev u (ladder i false))]

theorem site_bound (hp : Zone p.1 p.2.1) (hs : 0 < s)
    (hg : Ground p.1 p.2.1 p.2.2 L ψ)
    (hb : rate (gen p L) (W 0) s ≤ a) (i : Site L) (u : Wave (Site L)) :
    2 * (ev u (ladder i false)).re ≤ a * mass u +
      (ev u (gapOp p.1 p.2.1 p.2.2 0 (energy p.1 p.2.1 p.2.2 L ψ) L)).re / s := by
  by_cases he : ∃ σ, u σ ≠ 0
  · obtain ⟨σ,hσ⟩ := he
    obtain ⟨z,hz⟩ := normalize_wave u (mass_pos_at hσ)
    have h₁ := normalized hp hs hg hb i hz
    simp only [ev_scale,Complex.smul_re,smul_eq_mul,mass_smul] at h₁
    have h₂ : 0 < ‖z‖^2 := pos_of_mul_pos_left (b:=mass u)
      (by rw [mass_smul] at hz; rw [hz]; norm_num) (mass_nonneg _)
    apply le_of_mul_le_mul_left _ h₂
    rw [mul_div_assoc] at h₁
    linarith only [h₁]
  push Not at he
  rw [show u = 0 from funext he]
  simp [ev,mass]

theorem avg_bound (hp : Zone p.1 p.2.1) (hs : 0 < s)
    (hg : Ground p.1 p.2.1 p.2.2 L ψ)
    (hb : rate (gen p L) (W 0) s ≤ a) (R : ℕ) (u : Wave (Site L)) :
    2 * (ev u (wide L R false)).re ≤ a * mass u +
      (ev u (gapOp p.1 p.2.1 p.2.2 0 (energy p.1 p.2.1 p.2.2 L ψ) L)).re / s := by
  rw [wide,ev_smul,Complex.re_ofReal_mul,mul_left_comm,inv_mul_le_iff₀ (volume_pos R),
    collective,ev_sum,Complex.re_sum,mul_sum]
  apply (sum_le_sum (fun i _ => site_bound hp hs hg hb _ u)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

end XY.Square.Tower
