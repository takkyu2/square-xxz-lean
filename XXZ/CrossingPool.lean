module

public import XXZ.CrossingMany

/-!
# Uniform averaging of multi-particle estimates, including repeated sites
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

def pool (E : Finset (Y × Y)) (c : ℝ) := (c:ℂ) • ∑ e ∈ E, hop e.1 e.2

def weak (u : Wave Y) (σ : Config Y) (F G : Finset Y) (t : ℝ) :=
  ∀ x ∈ F, ∀ y ∈ G, ‖(hop x y *ᵥ u) σ‖ ≤ t*‖u σ‖

theorem full_add (l : List Y) (x : Y) (i : Bool) :
    full i (l ++ [x]) = full i l * ladder x i := by
  induction l with
  | nil => simp [full]
  | cons a l ih => rw [List.cons_append,full,ih,full,mul_assoc]

theorem append_pair (l m : List Y) (x y : Y) (hx : ∀ z ∈ m, x ≠ z) :
    full true l * full false m * hop x y = full true (l++[x]) * full false (m++[y]) := by
  have hh := full_commute (l:=[x]) (m:=m) (by simpa) true false
  rw [full,full,mul_one] at hh
  rw [hop,full_add,full_add,mul_assoc,← mul_assoc (full false m),← hh.eq]
  simp only [mul_assoc]

theorem pool_step (hc : 0 ≤ c) (he : c*E.card ≤ 1) (ha : 0 ≤ a)
    (h : ∀ e ∈ E, ‖((A * hop e.1 e.2) *ᵥ v) σ‖ ≤ a) :
    ‖((A * pool E c) *ᵥ v) σ‖ ≤ a := by
  rw [pool,Matrix.mul_smul,Finset.mul_sum,smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum h)) hc).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left ha he

theorem pool_row (hu : Upper.Law u) (hv : 0 ≤ u) (hp : ∀ σ, 0 < (u σ).re)
    (ht : 0 < t) (hc : 0 ≤ c) (he : c*E.card ≤ 1) (hE : E ⊆ F ×ˢ G)
    (hg : Disjoint F G) (hw : weak u σ F G t) (d : ℕ) :
    ‖((pool E c)^d *ᵥ u) σ‖ ≤ (d*t)^d*‖u σ‖ := by
  have hh (n : ℕ) (l m : List Y) (hl : l.length+n=d) (hm : m.length+n=d)
      (h₁ : ∀ x ∈ l, x ∈ F) (h₂ : ∀ x ∈ m, x ∈ G) :
      ‖((full true l * full false m * (pool E c)^n) *ᵥ u) σ‖ ≤ (d*t)^d*‖u σ‖ := by
    induction n generalizing l m with
    | zero =>
      rw [pow_zero,mul_one]
      exact many hu hv hp ht hl hm
        (fun x hx y hy => fun e => disjoint_left.mp hg (h₁ x hx) (e.symm ▸ h₂ y hy))
        (fun x hx y hy => hw x (h₁ x hx) y (h₂ y hy))
    | succ n ih =>
      rw [pow_succ',← mul_assoc,← mulVec_mulVec]
      apply pool_step hc he (by positivity)
      intro e hh
      obtain ⟨hx,hy⟩ := mem_product.mp (hE hh)
      rw [mulVec_mulVec,append_pair l m e.1 e.2 (fun z hz ez => disjoint_left.mp hg hx (ez.symm ▸ h₂ z hz))]
      apply ih
      · simp; omega
      · simp; omega
      · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro h₁ hx
      · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro h₂ hy
  simpa [full] using hh d [] [] (by simp) (by simp) (by simp) (by simp)

end XY.Square.Crossing
