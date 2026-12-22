module

public import XXZ.DeletionScales

/-!
# Exponential rarity of losing all directed transfers under adaptive deletions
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
variable {j₀ M₀ : ℕ} {δ γ : ℝ}

omit [Fintype Y] in
theorem loss {P Q : Finset Y} (hf : P ⊆ F) (hg : Q ⊆ G)
    (ht : (F.card:ℝ)*G.card - P.card*(Q.card:ℝ) ≤ r^2*((F.card:ℝ)*G.card)) :
    rate F G*((F ×ˢ G) \ (P ×ˢ Q)).card ≤ r^2 := by
  have h := product_subset_product hf hg
  rw [rate,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),card_product,card_product,
    Nat.cast_mul,Nat.cast_mul]
  rcases (show 0 ≤ (F.card:ℝ)*G.card by positivity).eq_or_lt with h₁ | h₁
  · rw [← h₁,_root_.inv_zero,zero_mul]; exact sq_nonneg _
  rw [inv_mul_le_iff₀ h₁,mul_comm _ (r^2)]
  exact ht

theorem all_pairs :
    ∀ p : Parameters, p ∈ Drive.regular → ∀ m : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ψ, InField p.1 p.2.1 p.2.2 h E L ψ →
    ∀ k : ℕ, 0 < k → ∀ F G : Finset (Site L), Disjoint F G → n*(k+4:ℝ)^2 ≤ F.card → n*(k+4:ℝ)^2 ≤ G.card →
    ∀ o : Site L, (∀ x ∈ F ∪ G, ∃ v : Cell, max v.1.natAbs v.2.natAbs ≤ n^(m+1)+2 ∧ o+x = project L v) →
    ∀ U : Finset (Config (Site L)), (∀ σ ∈ U, ∃ S ⊆ F, ∃ T ⊆ G,
      (F.card:ℝ)*G.card - S.card*(T.card:ℝ) ≤ r^2*((F.card:ℝ)*G.card) ∧
      ∀ x ∈ S, ∀ y ∈ T, ‖(hop x y *ᵥ ψ) σ‖ ≤ magnetization p^2/(48*k)*‖ψ σ‖) →
    ∑ σ ∈ U, ‖ψ σ‖^2 ≤ 4*((8*r/magnetization p^2)^k)^2 := by
  rintro p ⟨⟨ht,hk⟩,hm⟩ m r hr hu
  have hp : 0 < Cloud.level p := by unfold Cloud.level; positivity
  filter_upwards [scales ht hk hp hr hu m] with n hn
  filter_upwards [hn.self_of_nhds (Drive.zone_of (p:=p) ⟨ht,hk⟩)] with L hl
  filter_upwards [hl] with h hh
  intro E ψ hg k h₁ F G hd hF hG o hi U hU
  have he := hh E ψ (Upper.in_field.mp hg) k h₁ F G hd hF hG o hi
  rw [show 8*r/magnetization p^2 = 2*r/Cloud.level p by unfold Cloud.level; ring]
  apply he U
  intro σ hσ h'
  obtain ⟨S,hS,T,hT,hloss,hw⟩ := hU σ hσ
  apply h' S hS T hT (loss hS hT hloss)
  unfold weak
  rw [show Cloud.level p/(12*k) = magnetization p^2/(48*k) by unfold Cloud.level; ring]
  exact hw

end XY.Square.Deletion
