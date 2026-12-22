module

public import XXZ.TileCloud

/-!
# Derivation of the hierarchical plan from dyadic two-point bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}
  {d l w R : ℕ} {C : ℝ}

structure Quiet (ψ : Wave (Site L)) (δ C : ℝ) (w : ℕ) : Prop where
  mag : ∀ z, 8*δ ≤ (ev ψ (ladder z false)).re
  diag : ∀ z, cross ψ z z ≤ 1
  spatial : ∀ j : ℕ, 0 < j → ∀ x y, Grid w x → Grid w y → apartAt (2^j) x y →
    cross ψ (atSite L x) (atSite L y) ≤ C / (j:ℝ)^8

theorem Quiet.row (h : Quiet ψ δ C (2^l*n*k)) (hl : 0 < l)
    (hi : Grid k i) {z : Site L} (hz : z ∈ cloud L (2^l) n i) (hc : 0 ≤ C) :
    ∑ y ∈ cloud L (2^l) n i, cross ψ z y ≤ 1+n*(C/(l:ℝ)^8) := by
  let U := cloud L (2^l) n i
  have hd : 0 < 2^l := by positivity
  have he (y) (hy : y ∈ U.erase z) : cross ψ z y ≤ C/(l:ℝ)^8 := by
    obtain ⟨hne,hyy⟩ := mem_erase.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hyy
    exact h.spatial _ hl _ _ (patch_lift (tap_inside hd (mem_range.mp ha)) hi)
      (patch_lift (tap_inside hd (mem_range.mp hb)) hi)
      (tap_apart _ _ _ (by rintro rfl; contradiction))
  have hu : (U.erase z).card ≤ n :=
    (card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq (card_range n))
  rw [← add_sum_erase _ _ hz]
  apply add_le_add (h.diag _) ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  gcongr

theorem Quiet.plan (h : Quiet ψ δ C (2^l*n*units fan k)) (hl : 0 < l)
    (hw : 2^l*n*units fan k ≤ L) (hc : 0 ≤ C) (hn : 16*n*C ≤ (l:ℝ)^4)
    (hn' : 0 < n) :
    Plan ψ δ (cloud L (2^l) n) (Grid (units fan k)) n fan k budget (rate C l) := by
  have hd : 0 < 2^l := by positivity
  refine ⟨fun _ hi => cloud_card hd hw hi,fun _ _ z _ => h.mag z,
    fun _ hi _ hz => (h.row hl hi hz hc).trans (budget_open hc hl hn),
    ?_, fun j _ => budget_cost hc hl hn j, fun j _ => budget_ok j⟩
  intro j _ x y hx hy hf
  have sep (u v) (hu : Inside (2^l*n) (loc 0 (2^l*n) x) u)
      (hv : Inside (2^l*n) (loc 0 (2^l*n) y) v) : apartAt (2^(l+power j)) u v := by
    have ha : 2^(l+power j) ≤ 2^l*n*units fan j := by
      rw [pow_add,heights]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn')
    have hb := between hu hv hf
    unfold apartAt at hb ⊢
    omega
  constructor
  · apply disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨u,hu,rfl⟩ := cloud_inside hd h₁
    obtain ⟨v,hv,he⟩ := cloud_inside hd h₂
    exact different (sep u v hu hv) (by positivity)
      (at_inj hw (patch_lift hu hx) (patch_lift hv hy) he)
  · intro z h₁ a h₂
    obtain ⟨u,hu,rfl⟩ := cloud_inside hd h₁
    obtain ⟨v,hv,rfl⟩ := cloud_inside hd h₂
    simpa only [rate,Nat.cast_add] using h.spatial _ (by omega : 0 < l+power j)
      _ _ (patch_lift hu hx) (patch_lift hv hy) (sep u v hu hv)

end XY.Square.Tile
