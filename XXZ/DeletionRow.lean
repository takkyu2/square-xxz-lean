module

public import XXZ.CrossingRetain
public import XXZ.SwapProbability

/-!
# Directed disjoint transfers and row-dependent deletions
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

def Separate (E : Finset (Y × Y)) :=
  ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.2

omit [Fintype Y] in
theorem separate (hd : Disjoint F G) : Separate (F ×ˢ G) :=
  fun _ he _ hf h => disjoint_left.mp hd (mem_product.mp he).1 (h.symm ▸ (mem_product.mp hf).2)

theorem commute_same (x y : Y) (b : Bool) : Commute (ladder x b) (ladder y b) :=
  sub_eq_zero.mp (ad_equal_ladder x y b)

theorem Separate.hops (h : Separate E) (he : e ∈ E) (hf : f ∈ E) :
    Commute (hop e.1 e.2) (hop f.1 f.2) :=
  ((commute_same _ _ true).mul_right (show Commute (ladder e.1 true) (ladder f.2 false)
    from ladder_commute (h e he f hf) _ _)).mul_left
    ((show Commute (ladder e.2 false) (ladder f.1 true) from ladder_commute (h f hf e he).symm _ _).mul_right
      (commute_same _ _ false))

theorem Separate.single (h : Separate E) (he : e ∈ E) (hd : D ⊆ E) (c : ℝ) :
    Commute (hop e.1 e.2) (pool D c) :=
  (Commute.sum_right _ _ _ fun _ hf => h.hops he (hd hf)).smul_right _

theorem Separate.pools (h : Separate E) (hd : D ⊆ E) (c : ℝ) :
    Commute (pool E c) (pool D c) :=
  (Commute.sum_left _ _ _ fun _ he => h.single he hd c).smul_left _

theorem pool_sq (hc : 0 ≤ c) (hd : D ⊆ E) (h : c*D.card ≤ a) (v : Wave Y) (σ : Config Y) :
    ‖(pool D c *ᵥ v) σ‖^2 ≤ a*c*∑ e ∈ E, ‖(hop e.1 e.2 *ᵥ v) σ‖^2 := by
  let g (e : Y × Y) := ‖(hop e.1 e.2 *ᵥ v) σ‖
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h₁
  rw [pool,smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow]
  have h₂ : ‖∑ e ∈ D, (hop e.1 e.2 *ᵥ v) σ‖^2 ≤ D.card * ∑ e ∈ D, g e ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans h₁
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
  rw [← mul_assoc,show c^2*D.card = c*D.card*c by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h hc)
    (sum_le_sum_of_subset_of_nonneg hd fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg ((mul_nonneg hc (Nat.cast_nonneg _)).trans h) hc)

end XY.Square.Deletion
