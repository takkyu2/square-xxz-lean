module

public import XXZ.DeletionCost

/-!
# Uniform control even after the occupation word is revealed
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

def remnant (R : Config Y → Finset (Y × Y)) (c a : ℝ) (k : ℕ) (v : Wave Y) : Wave Y :=
  fun σ => ((((a:ℂ) • (1:Op Y)) - pool (R σ) c)^k *ᵥ v) σ

def quiet (E : Finset (Y × Y)) (c a r : ℝ) (k : ℕ) (v : Wave Y) :=
  ∀ d ≤ k, len (((a:ℂ) • (1:Op Y) - pool E c)^d *ᵥ v) ≤ r^d

theorem expansion (hr : Separate E) (hR : ∀ σ, R σ ⊆ E) (c a : ℝ) (k : ℕ) (v : Wave Y) :
    remnant R c a k v =
    ∑ d ∈ range (k+1), (k.choose d:ℂ) • removed (fun σ => E \ R σ) c
      (((a:ℂ) • (1:Op Y) - pool E c)^(k-d) *ᵥ v) d := by
  funext σ
  have hm : pool (E \ R σ) c + pool (R σ) c = pool E c := by
    simp only [pool,← smul_add,Finset.sum_sdiff (hR σ)]
  have hc : Commute (pool (E \ R σ) c) ((a:ℂ) • (1:Op Y) - pool E c) :=
    ((Commute.one_right _).smul_right _).sub_right (hr.pools sdiff_subset c).symm
  rw [remnant,show (a:ℂ) • (1:Op Y) - pool (R σ) c =
    pool (E \ R σ) c + ((a:ℂ) • (1:Op Y) - pool E c) by
        conv => rhs; rw [← hm]
        abel,
    add_count hc,Matrix.sum_mulVec,Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => by rw [smul_mulVec,← mulVec_mulVec]; rfl

theorem adapt (hr : Separate E) (hc : 0 ≤ c) (he : c*E.card ≤ 1) (hs : 0 ≤ r)
    (hR : ∀ σ, R σ ⊆ E) (hb : ∀ σ, c*(E \ R σ).card ≤ r^2) (hq : quiet E c a r k v) :
    len (remnant R c a k v) ≤ (2*r)^k := by
  rw [expansion hr hR,two_mul,add_pow]
  apply (len_sum ..).trans
  apply sum_le_sum
  intro d _
  rw [len_scale,Complex.norm_natCast,mul_comm _ (k.choose d:ℝ)]
  exact mul_le_mul_of_nonneg_left ((removal_len hr hc he (R:=fun σ => E \ R σ)
    (fun _ => sdiff_subset) hs hb d _).trans (mul_le_mul_of_nonneg_left
      (hq (k-d) (Nat.sub_le ..)) (pow_nonneg hs _))) (Nat.cast_nonneg _)

end XY.Square.Deletion
