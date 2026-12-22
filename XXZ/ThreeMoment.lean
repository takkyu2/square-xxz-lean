module

public import XXZ.ThreeCenter
public import XXZ.Skew

/-!
# A three-point estimate from the discriminant, with coincident sites allowed
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Three

open Upper Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C P : Op X}
  {i j k : X} {a b c : Bool} {q r s t : ℝ}

def dev (ψ : Wave X) (i : X) (a : Bool) := shift ψ (signed i a)
def link (ψ : Wave X) (i j : X) := corrY ψ 1 i j

theorem link_nonneg (h : Upper.Law ψ) (hr : Plain ψ) (i j : X) : 0 ≤ link ψ i j :=
  corrY_nonneg h hr (Flow.one ψ) i j

theorem mixed (h : Upper.Law ψ) (hr : Plain ψ) (i j : X) (a b : Bool) :
    -mean ψ (dev ψ i a * dev ψ j b) = (cov ψ 1 (signed i a) (signed j b)).re := by
  have hh : mean ψ 1 = 1 := by simp [mean,ev_one,h.unit]
  simp only [dev,shift,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,
    mean_smul,mean_sub,hh]
  rw [cov,mul_one,Complex.sub_re,Complex.mul_re,(fixed_signed i a).real hr]
  unfold mean
  ring

theorem second (h : Upper.Law ψ) (hr : Plain ψ) (i j : X) (a b : Bool) :
    |mean ψ (dev ψ i a * dev ψ j b)| ≤ link ψ i j := by
  rw [← abs_neg,mixed h hr]
  exact (Complex.abs_re_le_norm _).trans (cov_le h hr (Flow.one ψ) ..)

theorem third (h : Upper.Law ψ) (hr : Plain ψ) (i j k : X) (a b c : Bool) :
    |mean ψ (dev ψ i a * dev ψ j b * dev ψ k c)| ≤
      2 * (√(link ψ i j) * √(link ψ i k) * √(link ψ j k)) := by
  let p := mean ψ (dev ψ i a * dev ψ j b)
  let q := mean ψ (dev ψ i a * dev ψ k c)
  let u := mean ψ (dev ψ j b * dev ψ k c)
  let v := mean ψ (dev ψ i a * dev ψ j b * dev ψ k c)
  have hu : ∀ x : ℝ, u + x*v ≤ x*p * (x*q) := pencil h hr i j k a b c
  have he := discrim_le_zero (a:=p*q) (b:=-v) (c:=-u) (by
    intro x
    linarith only [hu x])
  have ha : v^2 ≤ 4 * (|p| * |q| * |u|) := by
    rw [← abs_mul,← abs_mul]
    unfold discrim at he
    linarith only [he,neg_le_abs (p*q*u)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (link_nonneg h hr i j),
    Real.sq_sqrt (link_nonneg h hr i k),Real.sq_sqrt (link_nonneg h hr j k)]
  norm_num
  exact ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (second h hr i j a b) (second h hr i k a c) (abs_nonneg _) (link_nonneg h hr i j))
    (second h hr j k b c) (abs_nonneg _)
    (mul_nonneg (link_nonneg h hr i j) (link_nonneg h hr i k))) (by norm_num))

theorem skew_third (h : Upper.Law ψ) (hr : Plain ψ) (i j k : X) (b c : Bool) :
    |mean ψ (skew i * dev ψ j b * dev ψ k c)| ≤
      4 * (√(link ψ i j) * √(link ψ i k) * √(link ψ j k)) := by
  have he : skew i = dev ψ i false + dev ψ i true := by
    have hz := congrArg Complex.re (skew_ev hr i)
    change mean ψ (skew i) = 0 at hz
    rw [skew,mean_add] at hz
    rw [dev,dev,shift,shift,sub_add_sub_comm,← add_smul,← Complex.ofReal_add,hz]
    simp [skew]
  rw [he,add_mul,add_mul,mean_add]
  apply (abs_add_le ..).trans
  linarith only [third h hr i j k true b c,third h hr i j k false b c]

end XY.Square.Three
