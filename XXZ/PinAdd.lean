module

public import XXZ.PinTangent

/-!
# Additivity lower bound for the infinitesimal joint response
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {ι : Type*} {l : Filter ι} {Q : ι → ℂ → ℂ → ℂ}
  {n e R : ι → ℝ} {f : ℝ → ℝ} {H : ι → ℂ → ℂ}

variable [l.NeBot]

theorem Tangent.gain (hg : Tangent f G) (h : Fan l Q n e C f)
    (hz : z ∈ right) (ha : 0 < a) : Real.exp (-2*a) ≤ ‖G z‖ := by
  obtain ⟨d,E,hd,hE,hr⟩ := relief h.lenses.exists.choose_spec.bound ha hz
  choose! R hR using fun (i : ι) (hi : Lens (Q i) (n i) C (e i)) (he : e i ≤ E) => hr hi he
  have he := h.small.eventually (ge_mem_nhds hE)
  have hh := (h.lenses.and he).mono fun i hi => hR i hi.1 hi.2
  obtain ⟨F,hf,hu⟩ := h.select (R:=R) hd (hh.mono fun i hi => hi.1)
  rw [hg.unique hf hz]
  exact hu z hz _ (hh.mono fun i hi => hi.2)

theorem Tangent.above (hg : Tangent f G) (h : Fan l Q n e C f)
    (hz : z ∈ right) : 1 ≤ ‖G z‖ := by
  have ht : Tendsto (fun a : ℝ => Real.exp (-2*a)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Continuous (fun a : ℝ => Real.exp (-2*a)) by fun_prop).continuousWithinAt
      (s:=Set.Ioi 0) (x:=0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact hg.gain h hz ha

theorem Fan.add (h : Fan l Q n e C f) (ha : ∀ x : ℝ, 0 < x → a*x ≤ f x)
    (hb : ∀ x : ℝ, 0 < x → b/x ≤ f x) : a + b ≤ f 1 := by
  obtain ⟨G,hg⟩ := h.tangent
  have h₁ (x : ℝ) (hx : 0 < x) : Real.exp (2*a*x) ≤ ‖G x‖ := by
    rw [hg.value hx,Real.exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha x hx) (by norm_num)
  have h₂ (x : ℝ) (hx : 0 < x) : Real.exp (2*b/x) ≤ ‖G x‖ := by
    rw [hg.value hx,Real.exp_le_exp,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb x hx) (by norm_num)
  have hu := two_real hg.diff (fun _ hz => hg.above h hz) h₁ h₂
  rw [← Complex.ofReal_one,hg.value zero_lt_one,Real.exp_le_exp] at hu
  linarith only [hu]

end XY.Square.Pin
