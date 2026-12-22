module

public import XXZ.SeedHeat

/-!
# Initial data for continuation at any ordered point on the two slices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Seed

open Finset Matrix Selection Pulse.Iso Three Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {u : Wave (Site q.L)} {f : Site q.L → ℝ}

def Slice (t K μ : ℝ) := Zone t K ∧ (K = 0 ∨ (0 ≤ K ∧ μ = 2*K))

theorem initial (hp : Slice t K μ) (hd : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {N} {q : Box t K μ}, PureField q → q.h ≤ 1 →
      Even (q.L+3) → δ ≤ (amplitude q.state).re → 1 ≤ (2:ℝ)^N*q.h →
        2^N ≤ q.L → Heat A q := by
  let D := max (16*Near.magnitude t K μ) 1
  let C := (D+2*t) / (2*t*min 1 δ)
  have ht := hp.1.pos
  have hs : 1 ≤ D := le_max_right ..
  have hD : 0 < D := by linarith
  have hc : 0 ≤ C := by unfold C; positivity
  have he : D+2*t ≤ 2*t*min 1 δ*C := by
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : 2*t*min 1 δ ≠ 0)).symm
  obtain ⟨A,ha,hf⟩ := heat D C hs hc
  refine ⟨A,ha,?_⟩
  intro N q hq hh hl hm hv hw
  refine hf ?_ hq hh hp.1 hv hw
  refine ⟨hs,hc,le_max_left ..,?_⟩
  rcases hp.2 with rfl|⟨hk,rfl⟩
  · have := hd.trans_le hm
    exact ⟨_,_,by positivity,by positivity,he.trans (by gcongr; exact min_le_of_right_le hm),xy hq ht⟩
  · have hi := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left 1 δ) (by positivity : 0 ≤ 2*t)) hc
    exact ⟨_,_,by positivity,ht.le,by linarith only [he,hi,ht],center hq ht.le hk hl⟩

end XY.Square.Seed
