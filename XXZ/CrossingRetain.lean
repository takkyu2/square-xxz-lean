module

public import XXZ.CrossingChoose

/-!
# A pointwise lower bound when every surviving pair is weak
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}

theorem term_norm (ha : 0 < a) (v : Wave Y) (A : Op Y) (σ : Config Y) (k d : ℕ) :
    ‖(((k.choose d:ℂ) • ((-A)^d * ((a:ℂ) • (1:Op Y))^(k-d))) *ᵥ v) σ‖ =
    (k.choose d:ℝ)*a^(k-d)*‖(A^d *ᵥ v) σ‖ := by
  rw [smul_pow,one_pow,Matrix.mul_smul,mul_one,← neg_one_smul ℂ A,smul_pow,
    smul_mulVec,smul_mulVec,smul_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_natCast,norm_pow,norm_neg,
    norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_assoc]

theorem retain (ha : 0 < a) (ht : 0 < t) (hk : 0 < k) (hh : 12*k*t ≤ a)
    (h : ∀ d : ℕ, ‖(A^d *ᵥ u) σ‖ ≤ (d*t)^d*‖u σ‖) :
    a^k*‖u σ‖/2 ≤ ‖((((a:ℂ) • (1:Op Y))-A)^k *ᵥ u) σ‖ := by
  let g (d : ℕ) := (((k.choose d:ℂ) • ((-A)^d * ((a:ℂ) • (1:Op Y))^(k-d))) *ᵥ u) σ
  have he : ‖g 0‖ = a^k*‖u σ‖ := by
    rw [show ‖g 0‖ = _ from term_norm ha u A σ k 0]
    simp
  have hx : ‖∑ i ∈ range k, g (i+1)‖ ≤ a^k*‖u σ‖/2 := by
    apply (norm_sum_le ..).trans
    apply le_trans (b:=∑ i ∈ range k, (a^k*‖u σ‖)*(1/4:ℝ)^(i+1))
    · apply sum_le_sum
      intro i hi
      have h₁ := choose_cost hk (Nat.succ_le_of_lt (mem_range.mp hi)) ha t ht.le hh
      rw [show ‖g (i+1)‖ = _ from term_norm ha u A σ k (i+1)]
      apply (mul_le_mul_of_nonneg_left (h (i+1)) (by positivity)).trans
      rw [← mul_assoc,mul_right_comm (a^k)]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    rw [← Finset.mul_sum,div_eq_mul_one_div (a^k*‖u σ‖)]
    exact mul_le_mul_of_nonneg_left (quarter_sum _) (by positivity)
  have hc : Commute (-A) ((a:ℂ) • (1:Op Y)) := (Commute.one_right _).smul_right _
  rw [sub_eq_add_neg,add_comm,add_count hc,Matrix.sum_mulVec,Finset.sum_apply,sum_range_succ']
  change _ ≤ ‖(∑ i ∈ range k, g (i+1)) + g 0‖
  have h₁ := norm_sub_le ((∑ i ∈ range k, g (i+1)) + g 0) (∑ i ∈ range k, g (i+1))
  rw [add_sub_cancel_left] at h₁
  linarith only [he,hx,h₁]

theorem weak_bound (hu : Upper.Law u) (hv : 0 ≤ u) (hp : ∀ σ, 0 < (u σ).re)
    (ha : 0 < a) (hk : 0 < k) (hc : 0 ≤ c) (he : c*E.card ≤ 1) (hE : E ⊆ F ×ˢ G)
    (hg : Disjoint F G) (hw : weak u σ F G (a/(12*k))) :
    a^k*‖u σ‖/2 ≤ ‖((((a:ℂ) • (1:Op Y))-pool E c)^k *ᵥ u) σ‖ := by
  have ht : 0 < a/(12*k) := by positivity
  exact retain ha ht hk (by rw [mul_div_cancel₀ _ (by positivity)])
    (pool_row hu hv hp ht hc he hE hg hw)

end XY.Square.Crossing
