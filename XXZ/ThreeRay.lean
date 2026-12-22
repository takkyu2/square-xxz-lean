module

public import XXZ.Gamma

/-!
# A real insertion before two ordered ladder pulses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Three

open Upper Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C P : Op X}
  {i j k : X} {a b c : Bool} {q r s t : ℝ}

theorem determinant {a b c d : ℝ}
    (hh : ∀ z : ℂ, 0 < z.im → a + Complex.I*c + z*(b + Complex.I*d) ≠ 0) :
    a*d ≤ b*c := by
  by_contra! h
  let u := (a:ℂ) + Complex.I*c
  let v := (b:ℂ) + Complex.I*d
  have hv : v ≠ 0 := by
    intro he
    have hj := congrArg Complex.re he
    have hk := congrArg Complex.im he
    simp [v] at hj hk
    simp [hj,hk] at h
  have hz : 0 < (-u/v).im := by
    rw [Complex.div_im,← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr hv)
    simp [u,v]
    linarith only [h]
  exact hh _ hz (by change u + -u/v * v = 0; rw [div_mul_cancel₀ _ hv,add_neg_cancel])

def mean (ψ : Wave X) (A : Op X) : ℝ := (ev ψ A).re

theorem mean_eq (hr : Plain ψ) (ha : Fixed A) : (mean ψ A:ℂ) = ev ψ A :=
  Complex.ext rfl (ha.real hr).symm

theorem mean_add (ψ : Wave X) (A B : Op X) :
    mean ψ (A+B) = mean ψ A + mean ψ B := by simp [mean,ev_add]
theorem mean_sub (ψ : Wave X) (A B : Op X) :
    mean ψ (A-B) = mean ψ A - mean ψ B := by simp [mean,ev_sub]
theorem mean_smul (ψ : Wave X) (A : Op X) (t : ℝ) :
    mean ψ ((t:ℂ) • A) = t * mean ψ A := by rw [mean,ev_smul,Complex.re_ofReal_mul]; rfl

def Reg (P : Op X) := ∃ (u : ℝ) (Q : Op X), P = (u:ℂ) • Q ∧ Upper.Good Q

theorem ray (h : Upper.Law ψ) (hr : Plain ψ) (hp : Reg P) (hf : Fixed P)
    (hn : mean ψ P ≠ 0) (i j : X) (b c : Bool) :
    mean ψ P * mean ψ (P * signed i b * signed j c) ≤
      mean ψ (P * signed i b) * mean ψ (P * signed j c) := by
  have ha : Upper.Line 1 (pulse (signed i b)) := by simpa using ladder_line i b zero_le_one
  have hb : Upper.Line 1 (pulse (signed j c)) := by simpa using ladder_line j c zero_le_one
  apply determinant
  intro z hz
  rw [mean_eq hr hf,mean_eq hr (hf.mul (fixed_signed j c)),
    mean_eq hr (hf.mul (fixed_signed i b)),
    mean_eq hr ((hf.mul (fixed_signed i b)).mul (fixed_signed j c))]
  have he : ev ψ P + Complex.I * ev ψ (P*signed j c) +
        z*(ev ψ (P*signed i b) + Complex.I*ev ψ (P*signed i b*signed j c)) =
      ev ψ (P * pulse (signed i b) z * pulse (signed j c) Complex.I) := by
    simp only [pulse,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,ev_add,ev_smul]
    ring
  rw [he]
  obtain ⟨u,Q,rfl,hq⟩ := hp
  have h₀ : ev ψ ((u:ℂ) • Q) ≠ 0 := by intro h; apply hn; rw [mean,h]; rfl
  rw [ev_smul] at h₀
  rw [Matrix.smul_mul,Matrix.smul_mul,ev_smul]
  refine mul_ne_zero (left_ne_zero_of_mul h₀) ?_
  have hh := h.nz (hb.left hq) (by simpa [pulse] using right_ne_zero_of_mul h₀) Complex.I (by simp)
  exact h.nz ((ha.left hq).right (hb.good Complex.I (by simp))) (by simpa [pulse] using hh) z hz

end XY.Square.Three
