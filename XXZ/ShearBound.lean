module

public import XXZ.ShearCurve

/-!
# A diagonal curvature estimate controlling two angular logarithmic derivatives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}

def slope (F : ℂ → ℂ → ℂ) := dx (dx F) 0 0 + dy (dx F) 0 0

theorem chain_x (h : Pair k n F) {f g : ℂ → ℂ} {u v : ℂ} (hf : HasDerivAt f u z)
    (hg : HasDerivAt g v z) :
    HasDerivAt (fun t => dx F (f t) (g t))
      (dx (dx F) (f z) (g z)*u + dy (dx F) (f z) (g z)*v) z :=
  chain (fun y => (h.left y).deriv_deg) (fun x => (h.mixed x).1) hf hg

theorem slope_im (h : Pair k n F) : (slope F).im = 0 := by
  have ht (a b : ℝ) : (dx F a b).im = 0 :=
    (h.left b).real_deriv (fun x => h.real x b) a
  have hh := (h.left 0).deriv_deg.real_deriv
    (fun x => show (dx F x 0).im = 0 by simpa using ht x 0) 0
  have hv := (h.mixed 0).1.real_deriv (fun y => by simpa using ht 0 y) 0
  simp only [Complex.ofReal_zero] at hh hv
  exact (Complex.add_im ..).trans (add_eq_zero_iff_eq_neg.mpr (hh.trans (by symm; rw [neg_eq_zero]; exact hv)))

theorem estimate (h : Pair k n F) (ho : dx F 0 0 + dy F 0 0 = 0)
    (a b : ℝ) (hz : 0 < z.im) :
    ‖dx F (turn a z) (turn b z) / F (turn a z) (turn b z) - dx F 0 0‖ ≤
      (‖z‖^2 / z.im) * (-(slope F).re) := by
  let g := fun w => dx F (turn a w) (turn b w) / F (turn a w) (turn b w)
  have hi (w : ℂ) (hw : 0 < w.im) : (g w).im ≤ 0 :=
    (h.left _).anti (fun x hx => h.regular x _ hx (turn_up b hw)) (turn_up a hw).le
      (h.regular _ _ (turn_up a hw) (turn_up b hw))
  have hd : DifferentiableOn ℂ g H := by
    intro w hw
    have ha := (turn_diff a hw).hasDerivAt
    have hb := (turn_diff b hw).hasDerivAt
    exact ((chain_x h ha hb).div (chain h.left h.right ha hb)
      (h.regular _ _ (turn_up a hw) (turn_up b hw))).differentiableAt.differentiableWithinAt
  have hg : HasDerivAt g (slope F) 0 := by
    have he := (chain_x h (turn_start a) (turn_start b)).fun_div
      (chain h.left h.right (turn_start a) (turn_start b)) (by simp [h.origin])
    simpa only [turn_zero,h.origin,mul_one,ho,mul_zero,sub_zero,one_pow,div_one,slope,g] using he
  have hu : g 0 = dx F 0 0 := by simp [g,h.origin]
  have hv : (g 0).im = 0 := by rw [hu]; simpa [h.origin] using h.real_x 0
  have hs := slope_nonpos hg hv hi
  have hx : ‖slope F‖ = -(slope F).re := by
    have ha : ((slope F).re:ℂ) = slope F := Complex.ext rfl (slope_im h).symm
    exact (congrArg norm ha).symm.trans ((Complex.norm_real _).trans (Real.norm_of_nonpos hs))
  simpa only [hu,hx] using julia hd hi hg hv hz

def α := 1 + Complex.I
def β := -1 + Complex.I

theorem turns (hs : 0 < s) :
    turn (1/(2*s)) ((2*s:ℝ)*Complex.I) = α*s ∧
    turn (-1/(2*s)) ((2*s:ℝ)*Complex.I) = β*s := by
  have hz : 0 < (((2*s:ℝ):ℂ)*Complex.I).im := by simpa
  constructor
  · rw [turn,div_eq_iff (turn_denom _ hz),α]
    push_cast
    have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hn]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [turn,div_eq_iff (turn_denom _ hz),β]
    push_cast
    have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hn]
    ring_nf
    rw [Complex.I_sq]
    ring

def diagVal (F : ℂ → ℂ → ℂ) (w : ℂ) := F (α*w) (β*w)

theorem axis_diff (h : Pair k n F) (w : ℂ) :
    HasDerivAt (diagVal F) (dx F (α*w) (β*w)*α + dy F (α*w) (β*w)*β) w := by
  unfold diagVal
  simpa only [mul_one] using chain h.left h.right
    ((hasDerivAt_id' w).const_mul α) ((hasDerivAt_id' w).const_mul β)

theorem axis_bound (h : Pair k n F) (ho : dx F 0 0 + dy F 0 0 = 0)
    (hs : 0 < s) :
    ‖deriv (diagVal F) s / diagVal F s - (dx F 0 0*α + dy F 0 0*β)‖ ≤
      4*s * (-(slope F + slope (fun x y => F y x)).re) := by
  have hz : 0 < (((2*s:ℝ):ℂ)*Complex.I).im := by simpa
  have hx := estimate h ho (1/(2*s)) (-1/(2*s)) hz
  have hy := estimate h.exchange ((add_comm ..).trans ho) (-1/(2*s)) (1/(2*s)) hz
  have hm : ‖((2*s:ℝ):ℂ)*Complex.I‖^2/(((2*s:ℝ):ℂ)*Complex.I).im = 2*s := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Complex.mul_I_im,Complex.ofReal_re,sq,mul_div_cancel_right₀ _ (by positivity)]
  rw [(turns hs).1,(turns hs).2,hm] at hx hy
  let f := diagVal F (s:ℂ)
  let u := dx F (α*s) (β*s)/f - dx F 0 0
  let v := dy F (α*s) (β*s)/f - dy F 0 0
  change ‖u‖ ≤ _ at hx
  change ‖v‖ ≤ _ at hy
  rw [(axis_diff h _).deriv,Complex.add_re]
  have he : (dx F (α*s) (β*s)*α+dy F (α*s) (β*s)*β)/f-(dx F 0 0*α+dy F 0 0*β) =
      u*α+v*β := by unfold u v; ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have ha : ‖α‖ ≤ 2 := (norm_add_le ..).trans (by simp; norm_num)
  have hb : ‖β‖ ≤ 2 := (norm_add_le ..).trans (by simp; norm_num)
  linarith only [hx,hy,mul_le_mul_of_nonneg_left ha (norm_nonneg u),
    mul_le_mul_of_nonneg_left hb (norm_nonneg v)]

end XY.Square.Shear
