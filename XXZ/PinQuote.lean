module

public import XXZ.PinRealize

/-!
# Real approximation at reciprocal pin amplitudes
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

def rate (T A : Op X) (s : ℝ) := peak (T + (s:ℂ) • A) / s

def direction (A B : Op X) (x : ℝ) := (x:ℂ) • A + (↑x⁻¹:ℂ) • B

omit [Fintype X] in
theorem dir_one (A B : Op X) : direction A B 1 = A+B := by simp [direction]

theorem dir_probe (ha : Probe A a) (hb : Probe B b) (hx : 0 < x) :
    Probe (direction A B x) (x*a+x⁻¹*b) :=
  (ha.scale hx.le).add (hb.scale (inv_pos.mpr hx).le)

theorem rate_price (T A B : Op X) (x s : ℝ) :
    rate T (direction A B x) s = price T A B (s*x) (s*x⁻¹)/s := by
  simp only [price,rate,feed,direction,Complex.ofReal_mul,smul_add,smul_smul,
    Complex.ofReal_inv,add_assoc]

theorem cost_real (h : Meter φ C) (ht : Base T) (ha : Probe A a) (hb : Probe B b)
    (hβ : 0 < β) (hs : 0 < s) (hc : C ≤ β*s*s) (hr : 0 < r) (x : ℝ) :
    |cost (scaled φ T A B β s) (β*s) r x - rate T (direction A B x) (s*r)| ≤ s/r := by
  rw [rate_price,cost,path,scaled,← Complex.ofReal_inv,← mul_assoc,← mul_assoc,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have hl := response_lower h ht ha hb hβ.le (s*r*x) (s*r*x⁻¹)
  have hu := response_upper h ht ha hb hβ.le (↑(s*r*x)) (↑(s*r*x⁻¹))
  rw [Complex.ofReal_re,Complex.ofReal_re] at hu
  have hn := (Real.exp_pos _).trans_le hl
  rw [← Real.le_log_iff_exp_le hn] at hl
  rw [← Real.log_le_iff_le_exp hn] at hu
  rw [abs_le]
  simp only [← div_eq_mul_inv] at hl hu
  constructor <;> field_simp <;> linarith only [hl,hu,hc]


theorem realize (ht : Base T) (ha : Probe A a) (hb : Probe B b) (hs : 0 < s) :
    ∃ (P : ℂ → ℂ → ℂ) (n : ℝ), Lens P n (a+b) s ∧
      ∀ r : ℝ, 0 < r → ∀ x : ℝ, |cost P n r x - rate T (direction A B x) (s*r)| ≤ s/r := by
  obtain ⟨φ,C,h⟩ := meter X
  let β := (C+1)/s/s
  have hc := h.nn
  have hβ : 0 < β := by unfold β; positivity
  have he : C ≤ β*s*s := by unfold β; field_simp; linarith
  exact ⟨_,_,lens h ht ha hb hβ hs he,fun _ hr => cost_real h ht ha hb hβ hs he hr⟩

end XY.Square.Pin
