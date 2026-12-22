module

public import XXZ.AtlasCone

/-!
# Physical consequences of a single lower estimate on the isotropic face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open EasyAxis

variable {t K μ d ε : ℝ} {ω : State}

theorem Invoice.around (h : Invoice) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
    (∀ t K μ, 0 < t → 1-ε < delta t K → delta t K ≤ 1 → |u t K μ| < ε →
      (K ≠ 2*t ∨ μ ≠ 4*t) → 4/25 < M t K μ ∧
      (∀ ω, Minimizes t K μ ω → 1/200 < condensate ω) ∧
      ∀ k, Optical t K μ k (drude t K μ k) ∧ 0 < drude t K μ k) ∧
    ∀ t K, 0 < t → 1 < delta t K → delta t K < 1+ε →
      ∀ ω, Minimizes t K (2*K) ω → 1/200 < bz ω := by
  obtain ⟨a,ha,ha',hl⟩ := h.left
  obtain ⟨b,hb,hr⟩ := h.right
  let ε := min a b
  have ea : ε ≤ a := min_le_left ..
  have eb : ε ≤ b := min_le_right ..
  refine ⟨ε,lt_min ha hb,ea.trans ha',?_,?_⟩
  · intro t K μ ht hk hu hm hn
    have hx := hl t K μ ht (by linarith) hu (hm.trans_le ea)
    have hj : 0 < J t := by unfold J; positivity
    have hp : 0 < K := (div_pos_iff_of_pos_right hj).mp (show 0 < K/J t by
      change 0 < delta t K; linarith)
    have hK : K ≤ 2*t := (div_le_one hj).mp hu
    have hz : (t,K,μ) ∈ Drive.qualified := by
      refine ⟨ht,?_⟩
      rcases hK.eq_or_lt with he | he
      · exact Or.inr ⟨he,hn.resolve_left (not_not.mpr he)⟩
      exact Or.inl (by rw [abs_of_pos hp]; exact he)
    refine ⟨hx,fun ω hw => ?_,fun k => ?_⟩
    · rw [(Drive.agree_of hz).M_sq hw]
      nlinarith only [hx]
    obtain ⟨ω,hw⟩ := ti_exists t K μ
    have hh := (Ripple.positive (t:=t) (K:=K) (μ:=μ) ⟨hz,by change 0 < M t K μ; linarith⟩).2 ω hw k
    exact ⟨(hh.1 _).mpr rfl,hh.2.1⟩
  · intro t K ht hk hu
    exact hr t K ht hk (by linarith)

theorem Invoice.upper (h : Invoice) :
    ∀ t K : ℝ, 0 < t → 1 < delta t K → delta t K ≤ 2 →
    width t K / J t ≤ 39 * Real.sqrt (delta t K - 1) := by
  intro t K ht hk hu
  have hj : 0 < J t := by unfold J; positivity
  obtain ⟨ω,hw⟩ := ti_exists t K (2*K)
  have hK : 2*t < K := (one_lt_div hj).mp hk
  have he := Pulse.Axis.width_upper ht hK.le hw
  have hl := (mul_le_mul_of_nonneg_left ((h.neel ht).trans (le_max_right (bz ω) _))
    (sq_nonneg (width t K))).trans he
  have ha : (width t K / J t)^2 * (81/10000) ≤ 4*((delta t K)^2-1) := by
    rw [delta,div_pow,div_pow]
    apply le_of_mul_le_mul_right _ (show 0 < J t ^ 2 by positivity)
    rw [mul_right_comm,div_mul_cancel₀ _ (by positivity : J t ^ 2 ≠ 0),
      mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity : J t ^ 2 ≠ 0),one_mul]
    exact hl
  have hb : 4*(delta t K ^ 2-1) ≤ 12*(delta t K - 1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hu)]
  have hs := Real.sq_sqrt (sub_nonneg.mpr hk.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  linarith only [ha,hb,hk]

end XY.Square.Dots.Atlas
