module

public import XXZ.DeletionShift

/-!
# Robust pair estimate for every small-source full-Fock ground state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Deletion

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Strand Crossing SwapTail
open Pulse.Iso

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}
  {R : Config Y → Finset (Y × Y)} {e f : Y × Y} {h : ℝ}
variable {L N b₀ : ℕ} {p q : Parameters} {S T : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}

theorem modulus_pair (u : Wave Y) (x y : Y) (σ : Config Y) :
    ‖(hop x y *ᵥ modulus u) σ‖ = ‖(hop x y *ᵥ u) σ‖ := by
  rw [hop,← mulVec_mulVec,← mulVec_mulVec,ladder_apply,ladder_apply,ladder_apply,ladder_apply]
  split_ifs <;> simp [modulus]

theorem pair (h : survives u F G c a r k σ) {S T : Finset Y} (hS : S ⊆ F) (hT : T ⊆ G)
    (h₁ : c*((F ×ˢ G) \ (S ×ˢ T)).card ≤ r^2) :
    ∃ x ∈ S, ∃ y ∈ T, a/(12*k)*‖u σ‖ < ‖(hop x y *ᵥ u) σ‖ := by
  have hh := h S hS T hT h₁
  unfold weak at hh
  push Not at hh
  exact hh

theorem robust (h : Cloud.Panel p q L b₀ s ε) (hp : 0 < Cloud.level p)
    (hq : Zone q.1 q.2.1) (hf : Sized q k r s S) (hg : Sized q k r s T)
    (hd : Disjoint S T) (hi : ∀ x ∈ S ∪ T, Cloud.Inside b₀ (o+x))
    (ht : FieldGround q.1 q.2.1 q.2.2 a H L ψ) (ha : 0 < a) (he : 2400*ε ≤ r^2)
    (hh : 4*|a| * ‖XY.transverse (Site L)‖ ≤ s^16) (hh' : |a| ≤ 1)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < k) :
    Sure ψ (4*((2*r/Cloud.level p)^k)^2)
      (survives ψ S T (rate S T) (Cloud.level p) r k) := by
  have hm := ht.modulus hq.pos.le ha.le
  have hw := located h hf hg hi hm he hh hh' hr hu
  have h₁ := Upper.source_law hq.pos.le hq.bound ha hm
  have h₂ (σ) : 0 < (modulus ψ σ).re := norm_pos_iff.mpr (Upper.everywhere hq.pos.le ha ht _)
  have hz := small h₁ (Faint.abs_positive ψ) h₂ hp hk (rate_nn S T) (rate_le S T) hr.le hd hw
  intro D hD
  have h₃ := hz D (by
    intro σ hσ h'
    apply hD σ hσ
    intro S' hS T' hT h₀ h₃
    exact h' S' hS T' hT h₀ (by
      intro x hx y hy
      rw [modulus_pair,show ‖modulus ψ σ‖ = ‖ψ σ‖ by simp [modulus]]
      exact h₃ x hx y hy))
  simpa only [wt,show ∀ σ, ‖modulus ψ σ‖ = ‖ψ σ‖ from fun σ => by simp [modulus]] using h₃

end XY.Square.Deletion
