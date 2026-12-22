module

public import XXZ.AimSupport

/-!
# Exact cancellation of the phase amplification error at reciprocal tilt
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {P : Marks X} {J : Marks (Site L)}

theorem boost (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (hk : 0 < k)
    (hu : mass u = 1) :
    (k:ℝ)^2 * (J.score q r (k:ℝ)⁻¹ u - J.value q r 0) ≤ J.delta (amplify u k) := by
  have h₁ := J.comp (rise u)
  have h₂ := mod_score hq hr J 0 hu
  let d := (light (modulus u) J.left - light u J.left) +
    (light (modulus u) J.right - light u J.right)
  have h₃ : J.score q r (k:ℝ)⁻¹ u - J.value q r 0 ≤ (k:ℝ)⁻¹ * J.delta u - d := by
    unfold Marks.score d
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
  rw [mul_sub,← mul_assoc,show (k:ℝ)^2 * (k:ℝ)⁻¹ = k by
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp]
  unfold Marks.delta d
  linarith only [(abs_le.mp (sine_bound u J.left k)).1,(abs_le.mp (sine_bound u J.right k)).2]

theorem defect_bound (h : J.value q r 0 ≤ J.score q r t u)
    (hr : 0 ≤ r) (hu : mass u = 1) (ha : ∀ x, light (modulus u) x ≤ a) (hk : k < J.n) :
    weight k * (a - light (modulus u) (J.point k)) ≤
      totalWeight J.n * a - J.value q r 0 + 2 * |t| := by
  refine (J.deficit ha hk).trans ?_
  have hh := (le_abs_self (t*J.delta u)).trans_eq (abs_mul ..)
  have hn := mul_le_mul_of_nonneg_left (delta_bound J hu) (abs_nonneg t)
  unfold Marks.score at h
  linarith only [h,hh,hn,mod_stack J u,mul_nonneg hr (cost_nn q u)]

end XY.Square.Aim
