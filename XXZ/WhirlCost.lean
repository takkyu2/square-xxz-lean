module

public import XXZ.WhirlArea

/-!
# Mean shear cost from the probability of a clear centre
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Whirl

open Finset XY.Square.Tile SwapTail Cut

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}
  {a b d : ℝ}

theorem cost (hu : mass ψ = 1) {G : Config (Site L) → Point → Prop}
    (hs : Sure ψ (1/2) (fun σ => AllClear (G σ) k))
    (he : rim k = m+1)
    (f : Config (Site L) → Point → ℝ) {a : ℝ} (ha : 1 ≤ a) :
    (len k:ℝ)^2 ≤ 32*Cut.mean ψ (fun σ => tab m (G σ) (f σ) (shape k a)) := by
  let T := univ.filter (fun σ => AllClear (G σ) k)
  have hl : 1/2 ≤ wt ψ T := by
    have hh := hs (univ.filter (fun σ => ¬AllClear (G σ) k)) (fun _ h => (mem_filter.mp h).2)
    have hv := sum_filter_add_sum_filter_not univ (fun σ => AllClear (G σ) k)
      (fun σ => ‖ψ σ‖^2)
    change wt ψ T + _ = mass ψ at hv
    unfold wt at hh
    linarith only [hh,hu,hv]
  let g := fun σ => ‖ψ σ‖^2 * tab m (G σ) (f σ) (shape k a)
  have hb : wt ψ T * (len k:ℝ)^2 ≤ 16*Cut.mean ψ (fun σ => tab m (G σ) (f σ) (shape k a)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (f:=g) (subset_univ T) (fun _ _ _ => mul_nonneg (sq_nonneg _) (tab_nn ..)))
      (by norm_num : (0:ℝ) ≤ 16))
    rw [wt,sum_mul,mul_sum]
    exact sum_le_sum fun σ hσ => by
      rw [show 16*g σ = ‖ψ σ‖^2*(16*tab m (G σ) (f σ) (shape k a)) by unfold g; ring]
      exact mul_le_mul_of_nonneg_left (work_ge (mem_filter.mp hσ).2 he ha _) (sq_nonneg _)
  linarith only [hb,mul_le_mul_of_nonneg_right hl (sq_nonneg (len k:ℝ))]

end XY.Square.Whirl
