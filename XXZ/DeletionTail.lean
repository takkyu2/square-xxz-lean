module

public import XXZ.DeletionAdapt

/-!
# Survival of a directed pair after arbitrary small deletions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Deletion

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Strand Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}
  {R : Config Y → Finset (Y × Y)} {e f : Y × Y} {h : ℝ}

def survives (u : Wave Y) (F G : Finset Y) (c a r : ℝ) (k : ℕ) (σ : Config Y) :=
  ∀ S ⊆ F, ∀ T ⊆ G, c*((F ×ˢ G) \ (S ×ˢ T)).card ≤ r^2 →
    ¬ weak u σ S T (a/(12*k))

theorem weight_bound (ha : 0 < a) (hl : len v ≤ (2*r)^k) (T : Finset (Config Y))
    (hh : ∀ σ ∈ T, a^k*‖u σ‖/2 ≤ ‖v σ‖) :
    wt u T ≤ 4*((2*r/a)^k)^2 := by
  have h₁ (σ) (h : σ ∈ T) : (a^k/2)^2*‖u σ‖^2 ≤ ‖v σ‖^2 := by
    rw [← mul_pow,div_mul_eq_mul_div]
    exact pow_le_pow_left₀ (by positivity) (hh σ h) _
  apply le_of_mul_le_mul_left _ (show 0 < (a^k/2)^2 by positivity)
  rw [wt,Finset.mul_sum]
  apply (sum_le_sum h₁).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)).trans
  rw [show (a^k/2)^2*(4*((2*r/a)^k)^2) = ((2*r)^k)^2 by
    rw [div_pow (2*r) a k]; field_simp; ring]
  exact (len_sq _).symm.trans_le (pow_le_pow_left₀ (len_nn _) hl _)

theorem small (hu : Upper.Law u) (hv : 0 ≤ u) (hp : ∀ σ, 0 < (u σ).re)
    (ha : 0 < a) (hk : 0 < k) (hc : 0 ≤ c) (he : c*(F ×ˢ G).card ≤ 1)
    (hs : 0 ≤ r) (hg : Disjoint F G) (hq : quiet (F ×ˢ G) c a r k u) :
    Sure u (4*((2*r/a)^k)^2) (survives u F G c a r k) := by
  intro T hT
  have aux (σ : Config Y) : ∃ D : Finset (Y × Y), D ⊆ F ×ˢ G ∧
      c*((F ×ˢ G) \ D).card ≤ r^2 ∧
      (σ ∈ T → a^k*‖u σ‖/2 ≤ ‖(((a:ℂ) • (1:Op Y) - pool D c)^k *ᵥ u) σ‖) := by
    by_cases ht : σ ∈ T
    · have hh := hT σ ht
      unfold survives at hh
      push Not at hh
      obtain ⟨S,hS,D,hD,hd,hw⟩ := hh
      have h₁ : S ×ˢ D ⊆ F ×ˢ G := product_subset_product hS hD
      have h₂ : c*(S ×ˢ D).card ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h₁)) hc).trans he
      exact ⟨_,h₁,hd,fun _ => weak_bound hu hv hp ha hk hc h₂ le_rfl (hg.mono hS hD) hw⟩
    exact ⟨_,Subset.rfl,by simp [sq_nonneg],fun h => False.elim (ht h)⟩
  choose R hR hb hh using aux
  exact weight_bound ha (adapt (separate hg) hc he hs hR hb hq) T hh

end XY.Square.Deletion
