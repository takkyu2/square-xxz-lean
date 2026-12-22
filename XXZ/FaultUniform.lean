module

public import XXZ.FaultEnergy

/-!
# Volume-independent choice of the weights for each prescribed margin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {p B r q s : ℝ}

theorem accurate (hr : 0 ≤ r) (hs : 0 < s) (hd : direct p B r s < q/4) :
    ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → Accuracy p B r s q t (K/2) := by
  let A := q/4 + 4*surcharge p r s
  let d := q/4 - direct p B r s
  have hp : 0 < d := sub_pos.mpr hd
  refine ⟨max 256 (max (2*A) (2*remain B / d)),fun t K ht hK => ?_⟩
  rw [max_le_iff,max_le_iff] at hK
  obtain ⟨h1,h2,h3⟩ := hK
  have hk := (le_div_iff₀ ht).mp h1
  have h0 : 0 < K/2 := by linarith
  refine ⟨ht,by linarith,hs,hr,?_,?_⟩
  · rw [add_comm,← le_sub_iff_add_le,← mul_div_assoc,div_le_iff₀ h0]
    have hm := (div_le_div_iff₀ hp ht).mp h3
    change _ ≤ d*(K/2)
    linarith
  · change t*A ≤ _
    linarith only [(le_div_iff₀ ht).mp h2]

theorem discounts (h : r < q) : ∃ a s : ℝ, 0 < a ∧ a ≤ 1 ∧ Route.premium a ≤ 2 ∧
    0 < s ∧ direct (Route.premium a) (Route.budget a) r s < q/4 := by
  have hc : Continuous Route.premium := by unfold Route.premium; fun_prop
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a ≤ 1 ∧ Route.premium a ≤ 2 ∧ Route.premium a*r < q := by
    have hh : Route.premium 0 = 1 := by norm_num [Route.premium]
    have hx : Tendsto Route.premium (𝓝[>] 0) (𝓝 1) := hh ▸ hc.continuousWithinAt
    have hy := hx.mul_const r
    rw [one_mul] at hy
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      hx.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),hy.eventually (gt_mem_nhds h)]
      with a ha hu hp hl using ⟨ha,le_of_lt hu,le_of_lt hp,hl⟩
  obtain ⟨a,ha,hu,hp,hl⟩ := h₁.exists
  let s := (q/4 - Route.premium a*r/4) / (2*(48+6*Route.budget a))
  have hn : 0 < 48+6*Route.budget a := by linarith [Route.budget_nonneg a]
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  refine ⟨a,s,ha,hu,hp,hs,?_⟩
  have he : s*(2*(48+6*Route.budget a)) = q/4 - Route.premium a*r/4 :=
    div_mul_cancel₀ _ (by positivity)
  unfold direct
  linarith

theorem eventually_gap (hr : 0 ≤ r) (h : r < q) (ha : ∀ᶠ L in atTop, HardBound L r) :
    ∃ N : ℝ, ∃ M : ℕ, ∀ t K, 0 < t → N ≤ K/t →
      0 ≤ 2*K-q*t ∧ ∀ L ≥ M, Even (L+3) → ChargeGap t K L (2*K-q*t) := by
  obtain ⟨a,s,hp,hu,hb,hs,hd⟩ := discounts h
  obtain ⟨N,hN⟩ := accurate hr hs hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp ha
  refine ⟨N,M,fun t K ht hk => ?_⟩
  have hc := hN t K ht hk
  exact ⟨hc.width_pos (zero_le_one.trans (gauge hp hu hb 0).half),
    fun L hl => hc.gap (gauge hp hu hb L) (hM L hl)⟩

end XY.Square.Walls
