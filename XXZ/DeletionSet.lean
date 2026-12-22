module

public import XXZ.DeletionTail

/-!
# Occupancy-robust exchange in arbitrary subsets of a fixed window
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

def rate (F G : Finset Y) : ℝ := ((F ×ˢ G).card:ℝ)⁻¹

omit [Fintype Y] in
theorem rate_nn (F G : Finset Y) : 0 ≤ rate F G := by unfold rate; positivity

omit [Fintype Y] in
theorem rate_le (F G : Finset Y) : rate F G*(F ×ˢ G).card ≤ 1 := by
  unfold rate
  by_cases h : (F ×ˢ G).card = 0
  · simp [h]
  rw [inv_mul_cancel₀ (by exact_mod_cast h)]

omit [Fintype Y] in
theorem set_mean (F : Finset Y) (d : Bool) :
    Cloud.sample (fun i : F => (i:Y)) d =
    (↑((F.card:ℝ)⁻¹):ℂ) • ∑ i ∈ F, ladder i d := by
  rw [Cloud.sample,Cloud.pop,Fintype.card_coe,Selection.collective,← Finset.sum_attach F]
  rfl

theorem pool_eq (F G : Finset Y) :
    (Cloud.sample (fun i : F => (i:Y)) false)ᴴ * Cloud.sample (fun i : G => (i:Y)) false =
      pool (F ×ˢ G) (rate F G) := by
  rw [Cloud.sample_adj,set_mean,set_mean,pool,rate,card_product,Nat.cast_mul,mul_inv,
    Complex.ofReal_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Finset.sum_mul,Finset.sum_product]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; rfl

end XY.Square.Deletion
