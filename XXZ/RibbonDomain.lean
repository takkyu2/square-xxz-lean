module

public import XXZ.PinReflect

/-!
# Strips of complex transverse fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}

def band := {z : ℂ | |z.im| < 1}

theorem real_in (x : ℝ) : (x:ℂ) ∈ band := by simp [band]
theorem zero_in : 0 ∈ band := by simp [band]

theorem band_open : IsOpen band := isOpen_lt Complex.continuous_im.abs continuous_const

theorem band_flip (h : z ∈ band) : conj z ∈ band := by
  simpa [band] using h

theorem band_convex : Convex ℝ band := by
  have he : band = {z | -1 < Complex.imLm z} ∩ {z | Complex.imLm z < 1} := by
    ext z
    exact (abs_lt (a:=z.im) (b:=(1:ℝ)))
  rw [he]
  exact (convex_halfSpace_gt Complex.imLm.isLinear (-1)).inter
    (convex_halfSpace_lt Complex.imLm.isLinear 1)

theorem band_sc : IsSimplyConnected band := by
  have : ContractibleSpace ↥band := band_convex.contractibleSpace ⟨0,zero_in⟩
  exact (inferInstance : SimplyConnectedSpace ↥band)

theorem mirror_diff (hs : IsOpen S) (hf : ∀ z ∈ S, conj z ∈ S) (hd : DifferentiableOn ℂ F S) :
    DifferentiableOn ℂ (mirror F) S := by
  apply hd.mul
  intro z hz
  have ha := (hd.differentiableAt (hs.mem_nhds (hf z hz))).conj_conj
  rw [starRingEnd_apply,starRingEnd_apply,star_star] at ha
  exact ha.differentiableWithinAt

def Lift (S : Set ℂ) (f : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧
    (∀ z ∈ S, ‖F z‖ ≤ Real.exp (2*f z.re)) ∧
    ∀ x : ℝ, (x:ℂ) ∈ S → F x = (Real.exp (2*f x) : ℂ)

theorem Lift.shift (h : Lift S f) (c : ℝ) : Lift S (fun x => f x - c) := by
  obtain ⟨F,hd,hu,he⟩ := h
  refine ⟨fun z => F z / (Real.exp (2*c):ℂ),hd.div_const _,?_,?_⟩
  · intro z hz
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      mul_sub,Real.exp_sub]
    exact div_le_div_of_nonneg_right (hu _ hz) (Real.exp_pos _).le
  intro x hx
  simp only [he _ hx,mul_sub,Real.exp_sub,Complex.ofReal_div]

end XY.Square.Ribbon
