module

public import XXZ.SourcesUnit

/-!
# Exact second-order response to a weak transverse tilt
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

theorem Curve.real_diff (hf : Curve d J X Y o false f) :
    DifferentiableAt ℝ (fun x : ℝ => realPart p (value d J X (x • Y) o false)) 0 ∧
    DifferentiableAt ℝ (fun x : ℝ => transPart p (value d J X (x • Y) o false)) 0 := by
  have h : DifferentiableAt ℂ f ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hf.smooth.diff.differentiableAt (small_open.mem_nhds Response.small_zero)
  have ha := h.hasDerivAt.real_of_complex.differentiableAt
  have hb := (h.hasDerivAt.const_mul Complex.I).real_of_complex.differentiableAt
  constructor
  · refine (((ha.const_mul 2).div_const (magnetization p))).congr_of_eventuallyEq ?_
    filter_upwards [Curvature.near_small] with x hx
    rw [hf.real _ hx]; rfl
  refine (((hb.const_mul 2).div_const (magnetization p))).congr_of_eventuallyEq ?_
  filter_upwards [Curvature.near_small] with x hx
  rw [hf.real _ hx,Complex.I_mul_re,transPart]
  ring

theorem radial (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p) (h : Cone X Y)
    (i : κ) (ha : longitudinal d J X 0 i = 1) :
    Curvature.Radial (fun x : ℝ => longitudinal d J X (x • Y) i)
      (fun x : ℝ => transverse d J X (x • Y) i) := by
  let o : Faint.Pts d.road := fun a => J a i
  obtain ⟨f,hf⟩ := curve d J h o false
  obtain ⟨g,hg⟩ := curve d J h o true
  have hb : transverse d J X 0 i = 0 := by
    have hh := unit_bound d J X 0 i
    rw [ha] at hh
    nlinarith
  let F := fun z => 4*(f z*g z)/(magnetization p:ℂ)^2
  have he : AnalyticAt ℂ F 0 :=
    ((analyticAt_const.mul ((hf.smooth.diff.analyticOnNhd small_open 0 Response.small_zero).mul
      (hg.smooth.diff.analyticOnNhd small_open 0 Response.small_zero))).div analyticAt_const (by
        exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hm.ne')))
  have hr (x : ℝ) (hx : (x:ℂ) ∈ small) :
      (F x).re = longitudinal d J X (x • Y) i ^ 2 + transverse d J X (x • Y) i ^ 2 :=
    real_mul hf hg hx
  have hz : (F 0).re = 1 := by
    simpa only [Complex.ofReal_zero,zero_smul,ha,hb,one_pow,
      show (0:ℝ)^2=0 by norm_num,add_zero] using hr 0 (by simpa using Response.small_zero)
  refine Curvature.radial_of_product he hz (Curvature.near_small.mono hr)
    (fun x => unit_bound d J X (x • Y) i) ?_ (by simpa using ha) (by simpa using hb)
    hf.real_diff.1.continuousAt hf.real_diff.2
  filter_upwards [Curvature.near_small] with x hx
  have hx' : |x| < 1/2 := by simpa [small] using hx
  have hh := Sources.radius hf hg h hx'
  unfold F
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re,div_le_iff₀ (by positivity),one_mul,
    ← Complex.ofReal_ofNat,Complex.re_ofReal_mul]
  linarith only [hh]

end XY.Square.Sources
