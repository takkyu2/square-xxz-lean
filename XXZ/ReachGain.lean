module

public import XXZ.ReachIdentify

/-!
# The bootstrap has a uniform margin at all sufficiently large separations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

variable {B : ℝ}

theorem bridge (h : Data D δ N q)
    (hx : 2^j ≤ span x) (hw : span x < pad N)
    (hu : 1 ≤ s) (hf : D*s^3 ≤ (2:ℝ)^j) :
    (spatialW q.state x).re ≤ D/s + 6*value q s := by
  have ha : Tile.Grid (pad N) (first x) := by unfold Tile.Grid first; unfold span at hw; dsimp; omega
  have hb : Tile.Grid (pad N) (last x) := by unfold Tile.Grid last; unfold span at hw; dsimp; omega
  have hi := range_bridge h.pars h.pure h.bound hu hf h.space ha hb
    ((far_iff ..).mp (by rwa [represent]))
  rw [Tile.cross,Tile.atSite,Tile.atSite,Decay.uniform_eval q.uniform,represent] at hi
  exact hi

theorem large (D : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ {t K μ N} {q : Box t K μ},
      Data D δ N q → Tile.Quiet q.v δ C (pad N) →
        ∀ x : Cell, 2^j ≤ span x → span x < pad N → (spatialW q.state x).re ≤ width (C/2) j := by
  obtain ⟨B,hB,hf⟩ := quiet_improve D hd hd' hc
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((Tile.absorb D 10).and (eventually_gt_atTop 0))
  have hp := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α:=ℝ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (8*m),
    hp.eventually (eventually_ge_atTop (2*(1+6*B)*16^10))] with j hj hh
  change 2*(1+6*B)*16^10 ≤ (j:ℝ)^2 at hh
  intro t K μ N q h hq x hx hw
  let k := j/8
  obtain ⟨he,hk⟩ := hm k (by unfold k; omega)
  have hj' : 0 < j := by omega
  have h₀ : 0 ≤ D := zero_le_one.trans h.pars.one
  have hl := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=k)
  have hu : D*(2^k)^3 ≤ (2:ℝ)^j := by
    have hv : D ≤ 2^k :=
      (le_mul_of_one_le_right h₀
        (one_le_pow₀ (by exact_mod_cast hk : (1:ℝ)≤k) (n:=10))).trans he
    apply (mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ (2^k)^3)).trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
  apply (bridge h hx hw hl hu).trans
  have h₁ : D/2^k ≤ 1/(k:ℝ)^10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact he
  have h₂ := (le_div_iff₀ (by positivity : 0 < (k:ℝ)^10)).mpr (hf h hq k _ le_rfl)
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 6))).trans
  rw [← mul_div_assoc,← add_div,width,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₃ : (j:ℝ) ≤ 16*k := by exact_mod_cast (show j ≤ 16*k by unfold k at *; omega)
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 10
  rw [mul_pow] at h₄
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (j:ℝ)^2)
  have hb : 0 ≤ 1+6*B := by linarith
  have hw' := le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ (j:ℝ)^2) hc
  linarith only [mul_le_mul_of_nonneg_right (hh.trans hw') (by positivity : 0 ≤ (k:ℝ)^10),
    mul_le_mul_of_nonneg_left h₄ hb]

theorem width_anti (hc : 0 ≤ C) (hj : 0 < j) (hk : j ≤ m) :
    width C m ≤ width C j := by
  unfold width
  gcongr

end XY.Square.Reach
