module

public import XXZ.DecaySpace
public import XXZ.DecayTime
public import XXZ.DecayRate

/-!
# Uniform perpendicular-spin decay on the repulsive particle-hole plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


theorem four {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a + b - c - d‖ ≤ 4 := by
  linarith only [ha,hb,hc,hd,norm_add_le a b,norm_sub_le (a+b) c,norm_sub_le (a+b-c) d]

theorem center (hr : Zone t K) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t K (2*K) ω → transverse ω = M t K (2*K) →
      (∀ x, ‖spatialW ω x‖ ≤ C * logEnvelope (1/6) ‖x‖) ∧
      ∀ F, Euclidean t K (2*K) ω F → ∀ s, 0 ≤ s →
        ‖temporalW F s‖ ≤ C * logEnvelope (1/6) s := by
  have ht := hr.pos
  have hp : 0 ≤ loss t := by unfold loss; positivity
  refine ⟨(16+2*loss t)*factor, by unfold factor; positivity, fun ω hw hm => ⟨?_,?_⟩⟩
  · intro x
    apply envelope (norm_nonneg _) (norm_nonneg _)
    · exact (four (hw.1.1.bound _) (hw.1.1.bound _) (hw.1.1.bound _) (hw.1.1.bound _)).trans
        (by linarith)
    exact fun L h => (spatial hr hk hw hm L x h).trans (by linarith)
  · intro F hf s hs
    apply envelope hs (norm_nonneg _)
    · exact (four (hf.2 _ _ s hs).1 (hf.2 _ _ s hs).1 (hf.2 _ _ s hs).1
        (hf.2 _ _ s hs).1).trans (by linarith)
    intro L hl
    exact (temporal hr hk hw hm hf L s (by linarith [show 0 ≤ (L+3:ℝ)^3 by positivity])).trans
      (by linarith)

end XY.Square.Decay
