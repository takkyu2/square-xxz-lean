module

public import XXZ.PinSum
public import XXZ.Branch

/-!
# A phase-independent analytic limit on reciprocal sources
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

def mirror (F : ℂ → ℂ) (z : ℂ) := F z * conj (F (conj z))

theorem reflect_norm (z : ℂ) : ‖mirror F z‖ = ‖F z‖ * ‖F (conj z)‖ := by
  simp [mirror]

theorem reflect_diff (h : DifferentiableOn ℂ F right) :
    DifferentiableOn ℂ (mirror F) right := by
  apply h.mul
  intro z hz
  have ha := (h.differentiableAt (open_right.mem_nhds (show conj z ∈ right from hz))).conj_conj
  rw [starRingEnd_apply,starRingEnd_apply,star_star] at ha
  exact ha.differentiableWithinAt

theorem reflect_real (F : ℂ → ℂ) (x : ℝ) : mirror F x = (‖F x‖:ℂ)^2 := by
  rw [mirror,Complex.conj_ofReal,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem real_unique (hd : DifferentiableOn ℂ F right) (hg : DifferentiableOn ℂ G right)
    (h : ∀ x : ℝ, 0 < x → F x = G x) : Set.EqOn F G right := by
  have he : Convex ℝ right := convex_halfSpace_gt Complex.reLm.isLinear 0
  refine (hd.analyticOnNhd open_right).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd open_right) he.isPreconnected (real_mem zero_lt_one) ?_
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] ((1:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using (ne_of_gt (show 1 < y from hy))
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y (zero_lt_one.trans hy)

theorem two_real (hd : DifferentiableOn ℂ F right) (hp : ∀ z ∈ right, 1 ≤ ‖F z‖)
    (ha : ∀ x : ℝ, 0 < x → Real.exp (a*x) ≤ ‖F x‖)
    (hb : ∀ x : ℝ, 0 < x → Real.exp (b/x) ≤ ‖F x‖) :
    Real.exp (a + b) ≤ ‖F 1‖ := by
  obtain ⟨f,hf,he⟩ := local_log hd (fun z hz =>
    norm_pos_iff.mp (zero_lt_one.trans_le (hp z hz)))
  have hu (z) (hz : z ∈ right) : ‖F z‖ = Real.exp (f z).re :=
    (congrArg norm (he z hz).symm).trans (Complex.norm_exp _)
  rw [hu 1 (by simp [right]),Real.exp_le_exp]
  refine two_costs hf (fun z hz => Real.one_le_exp_iff.mp ((hp z hz).trans_eq (hu z hz))) ?_ ?_
  · exact fun x hx => Real.exp_le_exp.mp ((ha x hx).trans_eq (hu _ (real_mem hx)))
  exact fun x hx => Real.exp_le_exp.mp ((hb x hx).trans_eq (hu _ (real_mem hx)))

end XY.Square.Pin
