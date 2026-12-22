module

public import XXZ.RillChart

/-!
# Transport cost between two rich insertion sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

theorem action {v : Site L → ℝ} (hv : chart R x v)
    (hc : |c| ≤ R) (hA : mild A b) (hb : 0 ≤ b) (ha : 0 ≤ a) (hu : mass ψ = 1)
    (h : ∀ i, cost ψ g (A i.1) i ≤ a^2) :
    SwapTail.action ψ (packet L R x) (g - Pass.moment (angle A v c)) ≤ (Pass.price R*(2*(a+loss R b)))^2 := by
  apply le_trans (b:=∑ _ ∈ packet L R x, (2*(a+loss R b))^2)
  · apply sum_le_sum
    intro i hi
    exact local_debit hv (mem_around.mp (mem_product.mp hi).1) hc hA hb ha hu (h i)
  rw [sum_const,nsmul_eq_mul,mul_pow (Pass.price R)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (le_self_pow₀ (price_one R) (by decide : (2:ℕ)≠0))
  rw [packet,card_product,card_univ,Fintype.card_bool,Pass.price]
  exact_mod_cast Nat.mul_le_mul_right 2 (around_card R x)

def Transport (ψ : Wave (Site L)) (δ : ℝ) (A : Site L → ℝ) (R : ℕ) (g : SwapTail.Test (Site L)) (b : ℝ) :=
  ∀ (x : Site L) (w : Cell), ∀ c : ℝ, |c| ≤ R → count w ≤ R → ∀ T : Finset (Config (Site L)),
    (∀ σ ∈ T, δ < Shear.rate ψ σ x false ∧ δ < Shear.rate ψ σ (x+project L w) false) →
    (∑ σ ∈ T, ‖ψ σ‖^2 * |((w.1:ℝ)+c)*A (x+project L w) - c*A x + Pass.change g x σ - Pass.change g (x+project L w) σ|) ≤ b

theorem transport (ht : 0 < t) (K μ : ℝ) (hd : 0 < δ) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L h E} {ψ : Wave (Site L)} {g : SwapTail.Test (Site L)} {a b : ℝ} {A : Site L → ℝ},
      2*R ≤ L → 0 < h → h ≤ 1 → FieldGround t K μ h E L ψ →
      0 ≤ a → 0 ≤ b → mild A b → (∀ i, cost ψ g (A i.1) i ≤ a^2) →
      Transport ψ δ A R g (C*(a+loss R b)) := by
  obtain ⟨m,hm⟩ := Pass.cutoff ht K μ (2*R)
  have hc := zero_lt_one.trans_le (price_one R)
  refine ⟨δ⁻¹^2*(2^m+4)*Pass.price R*2,by positivity,?_⟩
  intro L h E ψ g a b A hL hh hh' hg ha hb hA hu x w c hc' hw T hT
  have hℓ : 0 ≤ loss R b := by unfold loss; positivity
  obtain ⟨v,hv⟩ := local_chart x hL
  let y := x+project L w
  let l := variation ψ (g-Pass.moment (angle A v c)) (SwapTail.turn x y)
  have hl : ∑ σ, l σ ≤ (2^m+4:ℝ)*(Pass.price R*(2*(a+loss R b))) :=
    (hm hh hh' hg (local_run hw x) (action hv hc' hA hb ha hg.unit hu)).lift (Upper.everywhere ht.le hh hg)
      (by positivity) hg.unit
  have hi : (∑ σ ∈ T, l (toggle x σ)) ≤ (2^m+4:ℝ)*(Pass.price R*(2*(a+loss R b))) := by
    rw [← Equiv.sum_comp (flipPerm x) l] at hl
    exact (sum_le_sum_of_subset_of_nonneg (f:=fun σ => l (toggle x σ)) (subset_univ T)
      (by intros; unfold l variation; positivity)).trans hl
  apply le_trans _ ((mul_le_mul_of_nonneg_left hi (sq_nonneg δ⁻¹)).trans_eq
    (show δ⁻¹^2*((2^m+4:ℝ)*(Pass.price R*(2*(a+loss R b)))) = _ by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro σ hσ
  obtain ⟨hx,hx'⟩ := rich hd (hT σ hσ).1
  have hy : σ y = false := (rich hd (hT σ hσ).2).1
  have he : (g-Pass.moment (angle A v c)) (toggle x σ) - (g-Pass.moment (angle A v c)) (SwapTail.turn x y (toggle x σ)) =
      ((w.1:ℝ)+c)*A y - c*A x + Pass.change g x σ - Pass.change g y σ := by
    simp only [Pass.change,Pi.sub_apply,turn_flip (hx.trans hy.symm),Pass.insert _ hx,Pass.insert _ hy,angle,
      hv.zero,show v y = _ from hv w (by omega)]
    ring
  unfold l variation
  rw [he,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx' 2) (abs_nonneg _)

end XY.Square.Rill
