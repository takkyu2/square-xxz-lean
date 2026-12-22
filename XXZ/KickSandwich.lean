module

public import XXZ.KickSeries

/-!
# The compressed pulse has a quadratic high-energy multiplier
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}

def pulse (S A R : Op X) := S * (exp A * R * exp (-A)) * S

def response (A R : Op X) := A * (1-R) * A

theorem pulse_id (S A R : Op X) :
    pulse S A R - S^2 - S * response A R * S =
      S * (exp A * R * exp (-A) - (R + adOp A R + (1/2:ℝ) • adOp A (adOp A R))) * S +
      (S*R-S)*S + (S*A*(R*S-S) - (S*R-S)*A*S) +
      (1/2:ℝ) • (S*A*A*(R*S-S) + (S*R-S)*A*A*S) := by
  unfold pulse response adOp
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,mul_one,
    sq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  module

theorem prod (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖A*B‖ ≤ a*b :=
  (norm_mul_le ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem pulse_bound {R S : Op X} (hs : ‖S‖ ≤ 1) (hr : ‖R‖ ≤ 1) (ha : 2*‖A‖ ≤ 1/2)
    (h : ‖S*R-S‖ ≤ a) (h' : ‖R*S-S‖ ≤ a) :
    ‖pulse S A R - S^2 - S * response A R * S‖ ≤ 2*(2*‖A‖)^3 + 4*a := by
  have hu := show ‖A‖ ≤ 1 by linarith
  rw [pulse_id]
  have h₁ := prod (prod hs (second ha hr)) hs
  have h₂ := prod h hs
  have h₃ := (norm_sub_le ..).trans (add_le_add (prod (prod hs hu) h') (prod (prod h hu) hs))
  have h₄ := (norm_add_le ..).trans (add_le_add (prod (prod (prod hs hu) hu) h')
    (prod (prod (prod h hu) hu) hs))
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [show ∀ T : Op X, 1/2 * ‖T‖ = ‖(1/2:ℝ) • T‖ from fun T => by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]] at h₅
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)) h₅).trans_eq ?_)
  ring

theorem pulse_estimate {R S : Op X} (hs : ‖S‖ ≤ 1) (hr : ‖R‖ ≤ 1) (ha : ‖A‖ ≤ a)
    (hu : 0 ≤ s) (hh : 2*s*a ≤ 1/2) (h : ‖S*R-S‖ ≤ s^3) (h' : ‖R*S-S‖ ≤ s^3) :
    ‖pulse S (s • A) R - S^2 - (s^2) • (S * response A R * S)‖ ≤ (2*(2*a)^3+4)*s^3 := by
  have hn : 2*‖s • A‖ ≤ 2*s*a := by
    rw [norm_smul,Real.norm_of_nonneg hu,← mul_assoc]; gcongr
  have he := pulse_bound hs hr (hn.trans hh) h h'
  rw [response,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_smul,Matrix.smul_mul,
    ← sq] at he
  apply he.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hn 3) (by norm_num)) le_rfl)
  exact le_of_eq (by ring)

end XY.Square.Kick
