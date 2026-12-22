module

public import XXZ.CutSparse

/-!
# Positive probability and a lower bound on the expected projected cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

theorem chance (H : Plan ψ δ U V n fan k r c) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ)
    (hn : 5001 ≤ (8*δ)^2/24*n) :
    Sure ψ (1/2) (fun σ => OpenCut (passable ψ δ U V σ) k) := by
  let b := Real.exp (-((8*δ)^2/24)*↑(n*2^k:ℕ))
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hs (i : ℕ) : Sure ψ (↑(2^bits k:ℕ)*b)
      (fun σ => Clear (passable ψ δ U V σ) k (i,0)) := by
    have ha := Sure.bunch (cert k (i,0))
      (fun S σ => ∃ x ∈ S, passable ψ δ U V σ x)
      (fun _ hS => one_cert H ht hk hh hg hd hS)
    exact ha.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cert_count ..)) hb)
      (fun _ ha => ha)
  have hu := Sure.bunch (range (len k+1)) (fun i σ => Clear (passable ψ δ U V σ) k (i,0))
    (fun i _ => hs i)
  apply hu.mono _ (fun _ h i hi => h i (mem_range.mpr (by omega)))
  rw [card_range,← mul_assoc,← Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (total_count k)) hb).trans
  have hh' : (↑(5000*2^k+1:ℕ):ℝ) ≤ (8*δ)^2/24*↑(n*2^k:ℕ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 2^k),
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
  have hx := exponential hh'
  rw [pow_succ] at hx
  unfold b
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul]
  push_cast at *
  exact hx

def mean {X : Type} [Fintype X] (v : Wave X) (f : Config X → ℝ) :=
  ∑ σ, ‖v σ‖^2 * f σ

theorem cost (hu : mass ψ = 1) {G : Config (Site L) → Point → Prop}
    (hs : Sure ψ (1/2) (fun σ => OpenCut (G σ) k))
    (he : len k = m+1) (hm : 0 < m)
    (f : Config (Site L) → Point → ℝ) {a : ℝ} (ha : 1 ≤ a) :
    (len k:ℝ)^2 ≤ 8*mean ψ (fun σ => bill m (G σ) (f σ) a) := by
  let T := univ.filter (fun σ => OpenCut (G σ) k)
  have hl : 1/2 ≤ wt ψ T := by
    have hh := hs (univ.filter (fun σ => ¬OpenCut (G σ) k)) (fun _ h => (mem_filter.mp h).2)
    have hv := sum_filter_add_sum_filter_not univ (fun σ => OpenCut (G σ) k)
      (fun σ => ‖ψ σ‖^2)
    change wt ψ T + _ = mass ψ at hv
    unfold wt at hh
    linarith only [hh,hu,hv]
  let g := fun σ => ‖ψ σ‖^2 * bill m (G σ) (f σ) a
  have hb : wt ψ T * (len k:ℝ)^2 ≤ 4*mean ψ (fun σ => bill m (G σ) (f σ) a) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (f:=g) (subset_univ T) (fun _ _ _ => mul_nonneg (sq_nonneg _) (bill_pos ..)))
      (by norm_num : (0:ℝ) ≤ 4))
    rw [wt,sum_mul,mul_sum]
    exact sum_le_sum fun σ hσ => by
      rw [show 4*g σ = ‖ψ σ‖^2*(4*bill m (G σ) (f σ) a) by unfold g; ring]
      exact mul_le_mul_of_nonneg_left (area_cost (mem_filter.mp hσ).2 he hm ha _) (sq_nonneg _)
  linarith only [hb,mul_le_mul_of_nonneg_right hl (sq_nonneg (len k:ℝ))]

end XY.Square.Cut
