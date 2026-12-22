module

public import XXZ.PassPatch

/-!
# Absolute insertion costs controlled by bond strain and the source term
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}

def change (g : SwapTail.Test (Site L)) (x : Site L) (σ : Config (Site L)) :=
  g (toggle x σ) - g σ

def LocalCost (ψ : Wave (Site L)) (δ : ℝ) (R : ℕ) (g : SwapTail.Test (Site L)) (b : ℝ) :=
  ∀ (x : Site L) (w : Cell), count w ≤ R → ∀ T : Finset (Config (Site L)),
    (∀ σ ∈ T, δ < Shear.rate ψ σ x false ∧ δ < Shear.rate ψ σ (x+project L w) false) →
    (∑ σ ∈ T, ‖ψ σ‖^2 * |(w.1:ℝ) + change g x σ - change g (x+project L w) σ|) ≤ b

theorem move_cost (ht : 0 < t) (K μ : ℝ) (hd : 0 < δ) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L h E} {ψ : Wave (Site L)} {g : SwapTail.Test (Site L)} {a : ℝ},
      2*R ≤ L → 0 < h → h ≤ 1 → FieldGround t K μ h E L ψ →
      0 ≤ a → (∀ i, strain ψ g i ≤ a^2) → LocalCost ψ δ R g (C*a) := by
  obtain ⟨m,hm⟩ := cutoff ht K μ (2*R)
  have hc := zero_lt_one.trans_le (price_one R)
  refine ⟨δ⁻¹^2*(2^m+4)*price R,by positivity,?_⟩
  intro L h E ψ g a hL hh hh' hg ha hu x w hw T hT
  obtain ⟨v,hv⟩ := local_chart x hL
  let y := x+project L w
  let l := variation ψ (g-moment v) (SwapTail.turn x y)
  have hl : ∑ σ, l σ ≤ (2^m+4:ℝ)*(price R*a) :=
    (hm hh hh' hg (local_run hw x) (hv.action hu)).lift (Upper.everywhere ht.le hh hg)
      (by positivity) hg.unit
  have hi : (∑ σ ∈ T, l (toggle x σ)) ≤ (2^m+4:ℝ)*(price R*a) := by
    rw [← Equiv.sum_comp (flipPerm x) l] at hl
    exact (sum_le_sum_of_subset_of_nonneg (f:=fun σ => l (toggle x σ)) (subset_univ T)
      (by intros; unfold l variation; positivity)).trans hl
  apply le_trans _ ((mul_le_mul_of_nonneg_left hi (sq_nonneg δ⁻¹)).trans_eq
    (show δ⁻¹^2*((2^m+4:ℝ)*(price R*a)) = _ by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro σ hσ
  obtain ⟨hx,hx'⟩ := rich hd (hT σ hσ).1
  have hy : σ y = false := (rich hd (hT σ hσ).2).1
  have he : (g-moment v) (toggle x σ) - (g-moment v) (SwapTail.turn x y (toggle x σ)) =
      (w.1:ℝ) + change g x σ - change g y σ := by
    simp only [change,Pi.sub_apply,turn_flip (hx.trans hy.symm),insert v hx,insert v hy,
      hv.zero,show v y = _ from hv w (by omega)]
    ring
  unfold l variation
  rw [he,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx' 2) (abs_nonneg _)

theorem flip_cost (hd : 0 < δ) (ha : 0 ≤ a)
    (hf : debit ψ g (flipPerm x) ≤ a^2) (hu : mass ψ = 1)
    (T : Finset (Config (Site L))) (hT : ∀ σ ∈ T, δ < Shear.rate ψ σ x false) :
    ∑ σ ∈ T, ‖ψ σ‖^2 * |change g x σ| ≤ Real.sqrt δ⁻¹*a := by
  have he : ∑ σ ∈ T, SwapTail.jump ψ g (flipPerm x) σ ≤ (Real.sqrt δ⁻¹*a)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ δ⁻¹))
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (f:=fun σ => ‖ψ σ‖ * ‖ψ (flipPerm x σ)‖ * (g σ - g (flipPerm x σ))^2)
      (subset_univ T) (by intros; positivity)) (by positivity : 0 ≤ δ⁻¹))
    rw [mul_sum]
    apply sum_le_sum
    intro σ hσ
    rw [SwapTail.jump,sq ‖ψ σ‖,← mul_assoc δ⁻¹,mul_left_comm δ⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rich hd (hT _ hσ)).2 (norm_nonneg _)) (sq_nonneg _)
  have hh := jump_le zero_le_one (by positivity) (S:=T) (u:=ψ)
    ((wt_mono ψ (subset_univ T)).trans_eq (by rw [one_pow]; exact hu)) he
  rw [one_mul] at hh
  simp only [change,abs_sub_comm (g (toggle x _))]
  exact hh

end XY.Square.Pass
