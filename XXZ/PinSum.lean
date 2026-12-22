module

public import XXZ.PinPick

/-!
# Harnack at zero and infinity adds the two real-axis bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

theorem remove_slope (hd : DifferentiableOn ℂ F right) (hp : ∀ z ∈ right, F z ∈ right)
    (hx : ∀ᶠ x : ℝ in atTop, a*x ≤ (F x).re) (hz : z ∈ right) :
    a*z.re ≤ (F z).re := by
  have ht : Tendsto (fun x : ℝ => (x⁻¹:ℝ)) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hu : Tendsto (fun x : ℝ => z*(x:ℂ)⁻¹+1) atTop (𝓝 1) := by
    simpa using ((ht.ofReal.const_mul z).add_const 1)
  have hb := (hu.norm.pow 2).const_mul (F z).re
  simp only [norm_one,one_pow,mul_one] at hb
  apply ge_of_tendsto hb
  filter_upwards [hx,eventually_gt_atTop 0] with x hx h
  have h₀ : 0 < z.re := hz
  have hm := (mul_le_mul_of_nonneg_left hx (mul_pos h₀ h).le).trans (half_bound hd hp h hz)
  have he : z*(x:ℂ)⁻¹+1 = (z+x)/(x:ℂ) := by
    rw [add_div,div_self (by exact_mod_cast h.ne'),div_eq_mul_inv]
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_pow,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hm]

theorem reciprocal (hz : z ∈ right) : z⁻¹ ∈ right := by
  have ha : 0 < z.re := hz
  have hn : z ≠ 0 := fun h => by simp [h] at ha
  change 0 < (z⁻¹).re
  rw [Complex.inv_re]
  exact div_pos ha (Complex.normSq_pos.mpr hn)

theorem two_costs (hd : DifferentiableOn ℂ F right) (hp : ∀ z ∈ right, 0 ≤ (F z).re)
    (ha : ∀ x : ℝ, 0 < x → a*x ≤ (F x).re)
    (hb : ∀ x : ℝ, 0 < x → b/x ≤ (F x).re) :
    a + b ≤ (F 1).re := by
  suffices ∀ ε : ℝ, 0 < ε → a + b ≤ (F 1).re + ε + ε by
    by_contra! hh
    linarith only [hh,this ((a+b-(F 1).re)/4) (by linarith)]
  intro ε he
  have h₁ : ∀ z ∈ right, a*z.re ≤ (F z).re+ε := by
    intro z hz
    have hh := remove_slope (z:=z) (a:=a) (hd.add_const (ε:ℂ))
      (fun z hz => show 0 < (F z+(ε:ℂ)).re by simp; linarith [hp _ hz])
      (by filter_upwards [eventually_gt_atTop 0] with x hx; simp; linarith [ha x hx]) hz
    simpa only [Complex.add_re,Complex.ofReal_re] using hh
  let G : ℂ → ℂ := fun z => F z⁻¹ - a*z⁻¹ + ε + ε
  have hne (z) (hz : z ∈ right) : z ≠ 0 :=
    fun h => by simp [h,right] at hz
  have hm : Set.MapsTo (fun z : ℂ => z⁻¹) right right := fun _ hz => reciprocal hz
  have hdiff : DifferentiableOn ℂ G right := by
    have hi : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) right := differentiableOn_id.inv hne
    exact (((hd.comp hi hm).sub (hi.const_mul _)).add_const _).add_const _
  have hu (z) (hz : z ∈ right) : G z ∈ right := by
    change 0 < (G z).re
    simp only [G,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
    linarith only [he,h₁ _ (reciprocal hz)]
  have hv : ∀ᶠ x : ℝ in atTop, b*x ≤ (G x).re := by
    have ht : Tendsto (fun x : ℝ => a*x⁻¹) atTop (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).const_mul a
    filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds he)] with x hx hy
    have hh := hb x⁻¹ (by positivity)
    rw [div_inv_eq_mul] at hh
    change a*x⁻¹ < ε at hy
    simp only [G,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re,
      ← Complex.ofReal_inv]
    linarith only [hy,he,hh]
  have hh := remove_slope hdiff hu hv (z:=1) (by simp [right])
  simp [G] at hh
  linarith

end XY.Square.Pin
