module

public import XXZ.HeightWeights

/-!
# A four-point exchange inequality in the full occupation space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {x y i j : Y} {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}

theorem bits (hx : σ x = true) (hi : σ i = false) :
    (hop x i *ᵥ u) σ = u (toggle i (toggle x σ)) := by
  have hn : i ≠ x := fun e => Bool.noConfusion ((e ▸ hi : σ x = false).symm.trans hx)
  simp [hop,← mulVec_mulVec,ladder_apply,hx,hi,toggle,hn]

theorem hop_pos (hp : ∀ τ, 0 < (u τ).re) (hx : σ x = true) (hi : σ i = false) :
    0 < ‖(hop x i *ᵥ u) σ‖ := by
  rw [bits hx hi]
  exact (hp _).trans_le (Complex.re_le_norm _)

theorem choose_weights {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      α*γ*a ≤ 1 ∧ α*δ*b ≤ 1 ∧ β*γ*c ≤ 1 ∧ β*δ*d ≤ 1 ∧
      α*β*(γ*δ) = (a*d+b*c)⁻¹ := by
  refine ⟨1,a*b/(a*d+b*c),a⁻¹,b⁻¹,one_pos,by positivity,by positivity,by positivity,?_,?_,?_,?_,?_⟩
  · rw [one_mul,inv_mul_cancel₀ ha.ne']
  · rw [one_mul,inv_mul_cancel₀ hb.ne']
  · field_simp
    nlinarith only [mul_pos ha hd]
  · field_simp
    nlinarith only [mul_pos hb hc]
  field_simp

theorem plucker (hu : Upper.Law u) (hv : 0 ≤ u) (hp : ∀ τ, 0 < (u τ).re)
    (hx : σ x = true) (hy : σ y = true) (hi : σ i = false) (hj : σ j = false) :
    ‖(both x y i j *ᵥ u) σ‖ * ‖u σ‖ ≤
    4*(‖(hop x i *ᵥ u) σ‖*‖(hop y j *ᵥ u) σ‖+‖(hop x j *ᵥ u) σ‖*‖(hop y i *ᵥ u) σ‖) := by
  have ha := hop_pos hp hx hi
  have hb := hop_pos hp hx hj
  have hc := hop_pos hp hy hi
  have hd := hop_pos hp hy hj
  obtain ⟨α,β,γ,δ,hα,hβ,hγ,hδ,h₁,h₂,h₃,h₄,he⟩ := choose_weights ha hb hc hd
  have h := bound hu hv hp hx hi hα hβ hγ hδ h₁ h₂ h₃ h₄
  rw [he,mul_assoc,inv_mul_le_iff₀ (by positivity),mul_comm _ (4:ℝ)] at h
  exact h

end XY.Square.Height
