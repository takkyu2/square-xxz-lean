module

public import XXZ.AimDesign

/-!
# Uniform absolute magnetization at all sites on a soft family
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
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

theorem cap (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1) (ht : 0 < p.1)
    (he : 0 < ε) :
    ∀ᶠ a in F, ∀ x, 2*‖ev (α a) (ladder x false)‖ ≤ magnetization p + ε := by
  obtain ⟨s,N,hs,hh⟩ := Pin.uniform ht (lt_add_of_pos_right _ (half_pos he) :
    magnetization p < magnetization p + ε/2)
  have hz := h.zero.div_const s
  rw [zero_div] at hz
  filter_upwards [l.close.eventually (Metric.ball_mem_nhds _ hs),l.far.eventually
    (eventually_ge_atTop N),l.zone,hu,hz.eventually (ge_mem_nhds (half_pos he))]
    with a ha hN hq hm hc x
  have he' := (point_rate hq hs hm x).trans_lt (hh _ (Metric.mem_ball.mp ha) hq _ hN x)
  change cost (l.z a) (α a) / s ≤ ε/2 at hc
  rw [cost_eq,hm,mul_one] at hc
  rw [← neg_sub (energy ..) (bottom ..),neg_div] at he'
  linarith only [he',hc]

theorem cap_light (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1) (ht : 0 < p.1)
    (he : 0 < ε) :
    ∀ᶠ a in F, ∀ x, light (α a) x ≤ magnetization p + ε := by
  filter_upwards [cap h hu ht he] with a ha x
  exact le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)) (ha x)

theorem no_shade (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1) (ht : 0 < p.1)
    (hz : magnetization p = 0) (i : Cell) :
    Tendsto (fun a => Faint.read l α i a) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [cap h hu ht he] with a ha
  rw [Real.dist_eq,sub_zero]
  refine (Complex.abs_im_le_norm _).trans_lt ?_
  linarith only [ha (l.loc i a),he,hz]

end XY.Square.Aim
