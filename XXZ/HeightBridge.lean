module

public import XXZ.HeightScene

/-!
# An exchange compares the best vacancy in each of its two cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j x y z : Site L} {σ τ : Config (Site L)} {t₀ K μ h E : ℝ}
variable {F G R T : Finset (Site L)} {m ℓ : ℕ} {D : ℝ}

def fee (a c : ℝ) (k : ℕ) := 1+8*c*(12*(k:ℝ)/a)

theorem fee_ge (ha : 0 < a) (hc : 1 ≤ c) (k : ℕ) : 1 ≤ fee a c k := by
  have := zero_le_one.trans hc
  exact le_add_of_nonneg_right (by positivity)

theorem Scene.bridge (h : Scene ψ j T D c n σ) (hs : F ⊆ T) (hg : G ⊆ T)
    (hd : Disjoint F G) (hw : ∀ z ∈ F, ∀ y ∈ F, Close n z y)
    (hr : z ∈ F) (hu : x ∈ G) (ha : 0 < a) (hk : 0 < k)
    (he : a/(12*k)*‖ψ σ‖ < ‖(hop z x *ᵥ ψ) σ‖) :
    value ψ j D σ F ≤ fee a c k * value ψ j D σ G := by
  have hb := value_pos (ψ:=ψ) (σ:=σ) (j:=j) (S:=G) h.floor.le
  rcases le_or_gt (value ψ j D σ F) (value ψ j D σ G) with hl|hl
  · exact hl.trans (le_mul_of_one_le_left hb (fee_ge ha h.price _))
  have hp := norm_pos_iff.mpr (h.full σ)
  have hn : x ≠ z := fun e => disjoint_left.mp hd hr (e ▸ hu)
  have hh : 0 < ‖(hop z x *ᵥ ψ) σ‖ := lt_trans (by positivity) he
  rw [hop,← mulVec_mulVec,ladder_apply] at hh
  split at hh
  next hz =>
    rw [ladder_apply] at hh
    split at hh
    next hx' =>
      have hx : σ x = false := by simpa [hn] using hx'
      have h₁ := h.comp hs hg hd hw hr hu hz hx hl
      rw [bits hz hx,← lift_eq,lift_out hz hx] at he
      have h₂ := (mul_le_mul_of_nonneg_right he.le (hb.trans hl.le)).trans h₁
      have h₃ : 0 < a/(12*(k:ℝ))*‖ψ σ‖ := by positivity
      apply le_trans (b:=(8*c*(12*k/a))*value ψ j D σ G)
      · apply le_of_mul_le_mul_left _ h₃
        apply h₂.trans_eq
        field_simp
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hb
    simp at hh
  simp at hh

end XY.Square.Height
