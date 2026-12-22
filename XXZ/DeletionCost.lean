module

public import XXZ.DeletionRow

/-!
# Square-summed cost of arbitrary configuration-dependent omissions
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

def removed (R : Config Y → Finset (Y × Y)) (c : ℝ) (v : Wave Y) (k : ℕ) : Wave Y :=
  fun σ => ((pool (R σ) c)^k *ᵥ v) σ

theorem removal_bound (hr : Separate E) (hc : 0 ≤ c) (he : c*E.card ≤ 1)
    (hR : ∀ σ, R σ ⊆ E) (ha : 0 ≤ a) (hb : ∀ σ, c*(R σ).card ≤ a) (k : ℕ) (v : Wave Y) :
    mass (removed R c v k) ≤ a^k*mass v := by
  induction k generalizing v with
  | zero => simp [mass,removed]
  | succ k ih =>
    let g (e : Y × Y) := removed R c (hop e.1 e.2 *ᵥ v) k
    have h₁ (σ) : ‖removed R c v (k+1) σ‖^2 ≤ a*c*∑ e ∈ E, ‖g e σ‖^2 := by
      rw [removed,pow_succ' (pool _ _) k,← mulVec_mulVec]
      apply (pool_sq hc (hR σ) (hb σ) _ _).trans_eq
      congr 1
      refine sum_congr rfl fun e hi => ?_
      rw [mulVec_mulVec,((hr.single hi (hR σ) c).pow_right k).eq,← mulVec_mulVec]
      rfl
    have h₂ (e : Y × Y) : mass (g e) ≤ a^k*mass v :=
      (ih _).trans (mul_le_mul_of_nonneg_left (Kick.mass_short _ (XY.Square.Near.hop_le ..))
        (pow_nonneg ha _))
    apply (sum_le_sum (s:=univ) fun σ _ => h₁ σ).trans
    rw [← Finset.mul_sum,sum_comm]
    change a*c*∑ e ∈ E, mass (g e) ≤ _
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h₂ e) (mul_nonneg ha hc)).trans
    rw [sum_const,nsmul_eq_mul,show a*c*(E.card*(a^k*mass v)) =
      c*E.card*(a^(k+1)*mass v) by ring]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (mass_nonneg _)) he

theorem removal_len (hr : Separate E) (hc : 0 ≤ c) (he : c*E.card ≤ 1)
    (hR : ∀ σ, R σ ⊆ E) (ha : 0 ≤ a) (hb : ∀ σ, c*(R σ).card ≤ a^2) (k : ℕ) (v : Wave Y) :
    len (removed R c v k) ≤ a^k*len v := by
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg ha _) (len_nn _))
  rw [mul_pow,len_sq,len_sq,← pow_mul,mul_comm k,pow_mul]
  exact removal_bound hr hc he hR (sq_nonneg _) hb k v

theorem len_sum {ι : Type} (s : Finset ι) (V : ι → Wave Y) :
    len (∑ i ∈ s, V i) ≤ ∑ i ∈ s, len (V i) := by
  induction s using Finset.induction_on with
  | empty => simp [len_zero]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (len_add ..).trans (add_le_add le_rfl ih)

end XY.Square.Deletion
