module

public import XXZ.PanelShift
public import XXZ.Edge

/-!
# Convergence of the exact lower edge to the hard-square threshold
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

theorem hard_gap {q : ℝ} (hq : Csquare < q) :
    ∃ N : ℝ, ∃ M : ℕ, ∀ t K, 0 < t → N ≤ K/t →
      0 < 2*K-q*t ∧ 2*K-q*t ≤ width t K ∧
      ∀ L ≥ M, Even (L+3) → ChargeGap t K L (2*K-q*t) := by
  obtain ⟨r,hr,hu⟩ := exists_between hq
  obtain ⟨N,M,h⟩ := eventually_gap (Csquare_range.1.trans hr.le) hu (hard_bound hr)
  refine ⟨max N (q+1),M,fun t K ht hk => ?_⟩
  obtain ⟨hN,hq'⟩ := max_le_iff.mp hk
  obtain ⟨hn,hg⟩ := h _ _ ht hN
  have hp : 0 < 2*K-q*t := by
    linarith [(le_div_iff₀ ht).mp hq',mul_nonneg (Csquare_range.1.trans hq.le) ht.le]
  refine ⟨hp,width_of_gaps hn (frequently_atTop.mpr ?_),hg⟩
  intro n
  exact ⟨2*(n+M)+1,by omega,hg _ (by omega) ⟨n+M+2,by omega⟩⟩

theorem edge_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → |lowerEdge t K / t - Csquare| < ε := by
  obtain ⟨N,hN⟩ := edge_lower (Csquare-ε) (by linarith)
  obtain ⟨P,_,hP⟩ := hard_gap (show Csquare < Csquare+ε/2 by linarith)
  refine ⟨max N P,fun t K ht hk => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  have hh : lowerEdge t K/t ≤ Csquare+ε/2 := by
    rw [div_le_iff₀ ht,lowerEdge]
    linarith only [(hP _ _ ht hb).2.1]
  rw [abs_lt]
  constructor <;> linarith [hN _ _ ht ha]

theorem edge_limit (ht : 0 < t) :
    Tendsto (fun K => lowerEdge t K / t) atTop (𝓝 Csquare) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := edge_uniform ε he
  filter_upwards [eventually_ge_atTop (N*t)] with K hk
  rw [Real.dist_eq]
  exact hN _ _ ht ((le_div_iff₀ ht).mpr hk)

end XY.Square.Walls
