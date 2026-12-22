module

public import XXZ.ShearBound

/-!
# Decrease of a stable polynomial along a conjugate pair of rays
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}

def curvature (F : ℂ → ℂ → ℂ) := deriv (deriv (fun z => F z z)) 0

theorem second (h : Pair k n F) :
    curvature F = slope F + slope (fun x y => F y x) := by
  have he : deriv (fun z => F z z) = fun z => dx F z z + dy F z z := by
    funext z
    simpa only [mul_one] using (chain h.left h.right (hasDerivAt_id' z)
      (hasDerivAt_id' z)).deriv
  rw [curvature,he]
  have hu := chain_x h (hasDerivAt_id' 0) (hasDerivAt_id' 0)
  have hv := chain_x h.exchange (hasDerivAt_id' 0) (hasDerivAt_id' 0)
  simp only [mul_one] at hu hv
  exact (hu.fun_add hv).deriv

theorem decrease (h : Pair k n F) (ho : dx F 0 0 + dy F 0 0 = 0)
    (hp : ∀ s : ℝ, 0 ≤ s → ∃ x : ℝ, 0 ≤ x ∧ diagVal F s = x)
    (hs : 0 < s) (hc : -(curvature F).re ≤ b) (hb : 0 ≤ b)
    (hm : (dx F 0 0*α + dy F 0 0*β).re + 4*s*b ≤ -a) :
    (diagVal F s).re ≤ Real.exp (-a*s) := by
  let g : ℝ → ℝ := fun x => (diagVal F x).re
  have h0 : g 0 = 1 := by simp [g,diagVal,h.origin]
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < g x ∧ diagVal F x = (g x:ℂ) := by
    obtain ⟨v,hv,he⟩ := hp x hx
    rcases hx.eq_or_lt with hx|hx
    · subst x; simp [h0,diagVal,h.origin]
    have hn : diagVal F x ≠ 0 := h.regular _ _ (by simpa [α]) (by simpa [β])
    have hv' : 0 < v := lt_of_le_of_ne hv (by intro h'; rw [he,← h',Complex.ofReal_zero] at hn; exact hn rfl)
    simp [g,he,hv']
  have hd (x : ℝ) : HasDerivAt g (deriv (diagVal F) x).re x :=
    (axis_diff h _).differentiableAt.hasDerivAt.real_of_complex
  let f : ℝ → ℝ := fun x => Real.log (g x) + a*x
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f ((deriv (diagVal F) x).re/g x+a) x := by
    simpa only [f,mul_one] using ((hd x).log (hpos x hx).1.ne').fun_add
      ((hasDerivAt_id' x).const_mul a)
  have ht : AntitoneOn f (Set.Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hf x hx.1.le).deriv]
    have hl := (Complex.re_le_norm _).trans (axis_bound h ho hx.1)
    rw [← second h,Complex.sub_re,(hpos x hx.1.le).2,Complex.div_ofReal_re] at hl
    have hu : 4*x*(-(curvature F).re) ≤ 4*s*b :=
      (mul_le_mul_of_nonneg_left hc (by have := hx.1; positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith [hx.2]) hb)
    linarith only [hm,hu,hl]
  have ht' := ht (Set.left_mem_Icc.mpr hs.le) (Set.right_mem_Icc.mpr hs.le) hs.le
  change g s ≤ _
  rw [← Real.log_le_iff_le_exp (hpos s hs.le).1]
  simp only [f,h0,Real.log_one,mul_zero,add_zero] at ht'
  linarith

end XY.Square.Shear
