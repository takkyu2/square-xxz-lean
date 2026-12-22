module

public import XXZ.ShearRayleigh
public import XXZ.Number

/-!
# Particle and hole sources with identical transverse correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X} {σ : Config X} {i j : X}
  {L : ℕ} {t K μ h E : ℝ} {ψ : Wave (Site L)}

theorem flip_site (u : Wave X) (i : X) (b : Bool) :
    ev (holeWave u) (ladder i b) = ev u (ladder i (!b)) := by
  simpa [pureMoments,holes,flipW] using congrFun (hole_moments u).symm [(i,b)]

theorem flip_two (u : Wave X) (i j : X) (b c : Bool) :
    ev (holeWave u) (ladder i b * ladder j c) = ev u (ladder i (!b) * ladder j (!c)) := by
  simpa [pureMoments,holes,flipW] using congrFun (hole_moments u).symm [(i,b),(j,c)]

theorem flip_cost (u : Wave X) (i j : X) :
    ev (holeWave u) (W i * W j) = ev u (W i * W j) := by
  simp only [W,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,ev_smul,ev_sub,flip_two,
    Bool.not_false,Bool.not_true]
  ring

theorem flip_linear (u : Wave X) (i : X) :
    (ev (holeWave u) (ladder i false)).re = (ev u (ladder i false)).re := by
  rw [flip_site,← ladder_adj,ev_adjoint,Complex.conj_re]

theorem flip_transverse (u : Wave X) :
    ev (holeWave u) (XY.transverse X) = ev u (XY.transverse X) := by
  simp only [XY.transverse,ev_sum,ladder_adj,ev_add,flip_site,Bool.not_false,Bool.not_true,add_comm]

theorem flip_source (hg : FieldGround t K μ h E L ψ) :
    ∃ E', FieldGround t K (4*K-μ) h E' L (holeWave ψ) := by
  obtain ⟨E',v,hv⟩ := exists_field t K (4*K-μ) h L
  refine ⟨E',(hole_mass _).trans hg.unit,?_,hv.lower⟩
  apply (quadratic_kernel (ev_real_le_posSemidef (gap_hermitian _ _ _ _ _ _) hv.lower)).mp
  apply le_antisymm _ (hv.lower _)
  have h1 := hg.lower (holeWave v)
  have h2 := congrArg Complex.re hg.ev_zero
  have h3 := congrArg Complex.re hv.ev_zero
  have he := energy_complement t K (4*K-μ) hv.unit
  rw [sub_sub_cancel] at he
  rw [gap_energy,he,hole_mass,hv.unit,flip_transverse] at h1
  rw [gap_energy,hg.unit,Complex.zero_re] at h2
  rw [gap_energy,hv.unit,Complex.zero_re] at h3
  rw [gap_energy,energy_complement _ _ _ hg.unit,hole_mass,hg.unit,flip_transverse]
  linarith only [h1,h2,h3]

def rate (u : Wave X) (σ : Config X) (i : X) (b : Bool) : ℝ :=
  ‖(ladder i b *ᵥ u) σ‖ / ‖u σ‖

theorem flip_rate (u : Wave X) (σ : Config X) (i : X) :
    rate (holeWave u) σ i false = rate u (flipC σ) i true := by
  have he := hole_action [(i,false)] u σ
  simp only [wordOp_cons,wordOp_nil,mul_one,flipW,List.map_cons,List.map_nil,Bool.not_false] at he
  rw [rate,rate,he]
  rfl

theorem either_moment (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (T : Finset (Site L)) (hs : 0 < s) (b : Bool) :
    ∑ σ, ‖ψ σ‖^2 * Real.exp (-4*s*∑ i ∈ T, rate ψ σ i b) ≤
      Real.exp (4*s^2*(T.card + ∑ i ∈ T, ∑ j ∈ T, (ev ψ (W i * W j)).re) -
        2*s*∑ i ∈ T, (ev ψ (ladder i false)).re) := by
  cases b
  · exact moment ht hk hh (in_field.mpr hg) T hs
  obtain ⟨_,hf⟩ := flip_source hg
  have he := moment ht hk hh (in_field.mpr hf) T hs
  rw [← Equiv.sum_comp flipC]
  have hr (σ) (i) :
      ‖(ladder i false *ᵥ holeWave ψ) σ‖ / ‖holeWave ψ σ‖ = rate ψ (flipC σ) i true :=
    flip_rate ψ σ i
  simp only [hr,flip_cost,flip_linear] at he
  exact he

theorem sparse_rate (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) {T : Finset (Site L)} (ha : 0 < a)
    (hm : ∀ i ∈ T, a ≤ (ev ψ (ladder i false)).re)
    (hc : ∀ i ∈ T, ∑ j ∈ T, (ev ψ (W i * W j)).re ≤ 2)
    (b : Bool) (S : Finset (Config (Site L)))
    (hS : ∀ σ ∈ S, ∀ i ∈ T, rate ψ σ i b ≤ a/8) :
    ∑ σ ∈ S, ‖ψ σ‖^2 ≤ Real.exp (-(a^2/24)*T.card) := by
  let s := a/16
  have hs : 0 < s := by unfold s; positivity
  let x := 4*s*(T.card*(a/8))
  let v (σ : Config (Site L)) := ‖ψ σ‖^2 * Real.exp (-4*s*∑ i ∈ T, rate ψ σ i b)
  have he (σ) (hσ : σ ∈ S) : ‖ψ σ‖^2 ≤ Real.exp x * v σ := by
    have hr := sum_le_sum (hS σ hσ)
    rw [sum_const,nsmul_eq_mul] at hr
    unfold v
    rw [mul_left_comm,← Real.exp_add]
    apply le_mul_of_one_le_right (sq_nonneg _)
    apply Real.one_le_exp_iff.mpr
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hr hs.le]
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  have hv : ∑ σ ∈ S, v σ ≤ ∑ σ, v σ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => by unfold v; positivity
  apply (mul_le_mul_of_nonneg_left (hv.trans (either_moment ht hk hh hg T hs b))
    (Real.exp_pos x).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have hw := sum_le_sum hc
  have hi := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hw hi
  unfold x s
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg a),
    mul_le_mul_of_nonneg_left hi ha.le,
    mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α:=ℝ) T.card)]

end XY.Square.Shear
