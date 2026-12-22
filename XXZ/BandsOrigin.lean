module

public import XXZ.BandsTrial

/-!
# No zero-energy weight at nonsingular momenta and convex combination of the two measures
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}

def pin (x : ℝ) : ℝ := if x = 0 then 1 else 0

structure Capped (w : Law) (C : ℝ) : Prop where
  mono : ∀ {f g : ℝ → ℝ}, (∀ x, 0 ≤ x → f x ≤ g x) → w f ≤ w g
  inv : ∀ b : ℝ, w (inverseAt b) ≤ C

variable {w v : Law} {D a b : ℝ}

theorem Capped.origin (h : Capped w C) : w pin = 0 := by
  have hp : 0 ≤ w pin := by
    rw [← map_zero w]
    exact h.mono (by intro x _; simp [pin]; split <;> norm_num)
  by_contra he
  let b := (C+1) / w pin
  have hv : w (b • pin) ≤ w (inverseAt b) := by
    apply h.mono
    intro x hx
    by_cases e : x = 0
    · simp [pin,inverseAt,e]
    simpa [pin,inverseAt,e] using inv_nonneg.mpr hx
  have ht := hv.trans (h.inv _)
  rw [map_smul,smul_eq_mul,show b*w pin = C+1 from div_mul_cancel₀ _ he] at ht
  linarith

theorem Capped.positive (h : Capped w C) (hle : ∀ x, 0 < x → f x ≤ g x) :
    w f ≤ w g := by
  have hi : w f ≤ w (g + (f 0 - g 0) • pin) := by
    apply h.mono
    intro x hx
    rcases hx.eq_or_lt with e|e
    · subst x
      simp [pin]
    simpa [pin,e.ne'] using hle x e
  rwa [map_add,map_smul,h.origin,smul_zero,add_zero] at hi

def mix (a : ℝ) (w v : Law) : Law := (1-a) • w + a • v

theorem mix_apply (a : ℝ) (w v : Law) (f) : mix a w v f = (1-a)*w f + a*v f := rfl

theorem Capped.mix (hw : Capped w C) (hv : Capped v D) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Capped (mix a w v) ((1-a)*C + a*D) := by
  refine ⟨fun {_ _} h => ?_,fun x => ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (hw.mono h) (sub_nonneg.mpr ha'))
      (mul_le_mul_of_nonneg_left (hv.mono h) ha)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hw.inv x) (sub_nonneg.mpr ha'))
      (mul_le_mul_of_nonneg_left (hv.inv x) ha)

theorem Capped.majorant (h : Capped w C) (hb : 0 ≤ b)
    (hh : ∀ x, 0 < x → x * (f x - g x) ≤ b) :
    w f ≤ w g + b*C := by
  have hi : w (f - g) ≤ w (b • inverseAt 0) := by
    apply h.positive
    intro x hx
    change f x - g x ≤ b * inverseAt 0 x
    rw [inverseAt,ite_eq_right hx.ne',← div_eq_mul_inv,le_div_iff₀ hx,mul_comm]
    exact hh x hx
  rw [map_sub,map_smul,smul_eq_mul] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left (h.inv 0) hb]

end XY.Square.Bands
