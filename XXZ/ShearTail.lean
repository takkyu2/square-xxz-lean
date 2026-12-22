module

public import XXZ.ShearCost
public import XXZ.ShearRows
public import XXZ.ShearPoly
public import XXZ.ShearRoots

/-!
# Exponential lower-tail estimate for simultaneous particle insertion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X}

variable {σ : Config X}

theorem nz (hu : Upper.Law u) (hn : u σ ≠ 0) (T : Finset X) (hz : 0 < z.im) :
    run T u z σ ≠ 0 := by
  have he : ‖run T u 0 σ‖ ≤ spread T.card z 0 * ‖run T u z σ‖ :=
    row_bound hu σ hn (poly_line T) 0 hz
  intro h
  rw [run_zero,h,norm_zero,mul_zero] at he
  exact hn (norm_le_zero_iff.mp he)

def ratio (u : Wave X) (σ : Config X) (i : X) :=
  ((ladder i false *ᵥ u) σ / u σ).re

theorem restore (hu : Upper.Law u) (hv : Plain u) (hp : ∀ σ, 0 ≤ (u σ).re)
    (T : Finset X) (σ : Config X) (hs : 0 ≤ s) :
    ‖u σ‖^2 ≤ Real.exp (4*s*∑ i ∈ T, ratio u σ i) * ‖run T u (β*s) σ‖^2 := by
  by_cases hn : u σ = 0
  · rw [hn,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hd : Deg T.card (fun z => run T u z σ) :=
    Deg.sum _ _ fun τ _ => ((poly_line T).entries σ τ).mul_const (u τ)
  obtain ⟨p,_,he⟩ := hd
  change ∀ z, p.eval z = run T u z σ at he
  have hh : Free p := fun z hz => (he z).trans_ne (nz hu hn T hz)
  have hc (z) : p.eval (conj z) = conj (p.eval z) := by rw [he,he,run_conj hv]
  have hp' : 0 < (u σ).re := lt_of_le_of_ne (hp _) (by
    intro h
    apply hn
    exact Complex.ext h.symm (by simpa using (Complex.conj_eq_iff_im.mp (hv σ))))
  have h0 (x : ℝ) (hx : 0 ≤ x) : p.eval (x:ℂ) ≠ 0 := by
    rw [he]
    intro h
    have ht := hp'.trans_le (run_positive hp T hx σ)
    rw [h,Complex.zero_re] at ht
    exact lt_irrefl _ ht
  have hm : (Upper.slope p 0).re = ∑ i ∈ T, ratio u σ i := by
    have hq := (p.hasDerivAt 0)
    rw [funext he] at hq
    rw [Upper.slope,hq.unique (run_deriv u T σ),he,run_zero,lowering,Matrix.sum_mulVec,
      Finset.sum_apply,Finset.sum_div,Complex.re_sum]
    rfl
  have hy := lower p hs hh hc h0
  rwa [hm,he,he,run_zero] at hy

theorem sparse (hu : Upper.Law u) (hv : Plain u) (hp : ∀ σ, 0 ≤ (u σ).re)
    (ht : StableTable (pureMoments u)) (ha : 0 < a)
    (hm : ∀ i ∈ T, a ≤ (ev u (ladder i false)).re) (hc : ∀ i ∈ T, ∑ j ∈ T, corrY u 1 i j ≤ 2)
    (S : Finset (Config X)) (hS : ∀ σ ∈ S, ∑ i ∈ T, ratio u σ i ≤ a*T.card/8) :
    ∑ σ ∈ S, ‖u σ‖^2 ≤ Real.exp (-(a^2/24)*T.card) := by
  let s := a/12
  have hs : 0 < s := by unfold s; positivity
  let x := 4*s*(a*T.card/8)
  have he (σ) (hσ : σ ∈ S) : ‖u σ‖^2 ≤ Real.exp x * ‖run T u (β*s) σ‖^2 :=
    (restore hu hv hp T σ hs.le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hS σ hσ) (by positivity))) (sq_nonneg _))
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  have ht' : ∑ σ ∈ S, ‖run T u (β*s) σ‖^2 ≤ mass (run T u (β*s)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  apply (mul_le_mul_of_nonneg_left (ht'.trans (upper ht hv hu.unit hm ha hc)) (Real.exp_pos x).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold x s
  exact le_of_eq (by ring)

end XY.Square.Shear
