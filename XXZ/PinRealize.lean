module

public import XXZ.PinResponse

/-!
# A finite-dimensional realization of the analytic hypotheses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

def scaled (φ : Op X →L[ℂ] ℂ) (T A B : Op X) (β s : ℝ) (z w : ℂ) :=
  response φ T A B β (s*z) (s*w)

theorem lens (h : Meter φ C) (ht : Base T) (ha : Probe A a) (hb : Probe B b)
    (hβ : 0 < β) (hs : 0 < s) (hc : C ≤ β*s*s) :
    Lens (scaled φ T A B β s) (β*s) (a+b) s := by
  refine ⟨mul_pos hβ hs,add_nonneg ha.nn hb.nn,hs.le,?_,?_,?_,?_,?_⟩
  · intro S f g hf hg
    exact response_diff _ _ _ _ _ (hf.const_mul _) (hg.const_mul _)
  · intro z w hz hw
    unfold scaled response
    rw [Complex.coe_smul]
    exact h.alive ((feed_ready ht ha hb (by simpa using mul_nonneg hs.le hz)
      (by simpa using mul_nonneg hs.le hw)).good hβ.le)
  · intro z w
    refine (response_upper h ht ha hb hβ.le _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have hu := mul_le_mul_of_nonneg_left
      (abs_le.mp (price_abs ht ha hb (s*z.re) (s*w.re))).2 hβ.le
    rw [abs_mul,abs_mul,abs_of_pos hs] at hu
    linarith only [hc,hu]
  · intro x y
    simp only [scaled,← Complex.ofReal_mul]
    refine le_trans (Real.exp_le_exp.mpr ?_) (response_lower h ht ha hb hβ.le _ _)
    have hu := mul_le_mul_of_nonneg_left
      (abs_le.mp (price_abs ht ha hb (s*x) (s*y))).1 hβ.le
    rw [abs_mul,abs_mul,abs_of_pos hs] at hu
    linarith only [hc,hu]
  intro z w hz hw
  have hh := response_gain h ht ha hb hβ.le (z:=(s:ℂ)*z) (w:=(s:ℂ)*w)
    (by simpa using mul_nonneg hs.le hz) (by simpa using mul_nonneg hs.le hw)
  simpa only [scaled,Complex.im_ofReal_mul,Complex.ofReal_mul,mul_assoc] using hh

end XY.Square.Pin
