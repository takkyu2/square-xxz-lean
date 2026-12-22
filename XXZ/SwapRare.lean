module

public import XXZ.SwapSeries
public import XXZ.Skew

/-!
# Suppression of unlikely neighbouring exchanges under the exact Fock law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {X : Type} [Fintype X] {A : Op X} {u v : Wave X} {ψ : Wave (Site L)}

def loss (D : ℝ) (n : ℕ) := 16*D*((n:ℝ)+1)^3*(2*n+1)

theorem oriented (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : FieldGround t K μ h E L ψ) (hn : 0 < n)
    (x : Site L) (a b : Bool) (S : Finset (Config (Site L)))
    (hS : ∀ σ ∈ S, σ x ≠ b ∧ σ (x + project L (step a)) = b ∧
      loss (32*B t K μ) n * ‖ψ σ‖ ≤ t * ‖ψ (σ ∘ Equiv.swap x (x + project L (step a)))‖) :
    t * ∑ σ ∈ S, ‖ψ (σ ∘ Equiv.swap x (x + project L (step a)))‖^2 ≤
      2*(2*n+1:ℝ)*(32*B t K μ)*((n:ℝ)+1)/4^n := by
  let y := x + project L (step a)
  let e := Equiv.swap x y
  let v (σ : Config (Site L)) := if σ ∈ S then ‖ψ (σ ∘ e)‖ else 0
  let D := 32*B t K μ
  let P := ∑ σ ∈ S, ‖ψ (σ ∘ e)‖^2
  let Q := ∑ σ, v σ * ‖ψ σ‖
  have hv (σ) : 0 ≤ v σ := by unfold v; split <;> positivity
  have hm : mass (pair v) ≤ 1 := by
    rw [← hg.unit,← move_mass e ψ]
    apply sum_le_sum
    intro σ _
    simp only [pair,v,move,Complex.norm_real,Real.norm_eq_abs]
    split <;> simp
  have hq : loss D n * Q ≤ t * P := by
    simp only [Q,v,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,P,mul_sum]
    refine sum_le_sum fun i hi => ?_
    convert mul_le_mul_of_nonneg_left (hS i hi).2.2 (norm_nonneg (ψ (i ∘ e))) using 1 <;>
      dsimp only [D,e,y] <;> ring
  let U := pin x b *ᵥ modulus ψ
  let H := gapOp t K μ h E L
  have he : t * P ≤ -(br (pair v) (H *ᵥ U)).re := by
    simp only [br,pair,Complex.conj_ofReal,Complex.re_sum,Complex.re_ofReal_mul,v,ite_mul,
      zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,P,mul_sum,← sum_neg_distrib]
    apply sum_le_sum
    intro σ hσ
    obtain ⟨hx,hy,_⟩ := hS σ hσ
    have hz : U σ = 0 := by unfold U; rw [pin_apply,ite_eq_right hx]
    have hu (τ) : 0 ≤ (U τ).re := by
      unfold U; rw [pin_apply]
      split <;> simp [modulus]
    have hw : swapWeight L σ U x a = (‖ψ (σ ∘ e)‖:ℂ) := by
      simp only [swapWeight,ite_eq_right (show σ x ≠ σ (x+project L (step a)) by rwa [hy])]
      unfold U; rw [pin_apply,ite_eq_left (by simpa using hy)]
      rfl
    have hb := (off (K:=K) (μ:=μ) (E:=E) ht.le hh.le hz hu x a).2
    rw [hw,Complex.ofReal_re] at hb
    rw [sq,mul_left_comm,← mul_neg]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hm' := he.trans ((neg_le_abs _).trans (mix ht.le hh hh' hg hv hm x b hn))
  change t * P ≤ (2*n+1:ℝ) * (2*Q/meshD D n + D*((n:ℝ)+1)/4^n) at hm'
  change t * P ≤ 2*(2*n+1:ℝ)*D*((n:ℝ)+1)/4^n
  rw [meshD,div_inv_eq_mul] at hm'
  unfold loss at hq
  rw [div_eq_mul_inv] at hm' ⊢
  linarith only [hm',hq]

theorem rare (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : FieldGround t K μ h E L ψ) (hn : 0 < n)
    (x : Site L) (a : Bool) (S : Finset (Config (Site L)))
    (hS : ∀ σ ∈ S, σ x ≠ σ (x + project L (step a)) ∧
      loss (32*B t K μ) n * ‖ψ (σ ∘ Equiv.swap x (x + project L (step a)))‖ ≤ t * ‖ψ σ‖) :
    t * ∑ σ ∈ S, ‖ψ σ‖^2 ≤
      4*(2*n+1:ℝ)*(32*B t K μ)*((n:ℝ)+1)/4^n := by
  let y := x + project L (step a)
  let e := Equiv.swap x y
  let T := S.map (actConfig e).toEmbedding
  have hi (σ : Config (Site L)) : (σ ∘ e) ∘ e = σ := by
    ext z
    simp [e]
  have hT (σ : Config (Site L)) (hσ : σ ∈ T) :
      σ x ≠ σ y ∧ loss (32*B t K μ) n * ‖ψ σ‖ ≤ t * ‖ψ (σ ∘ e)‖ := by
    obtain ⟨τ,ht,rfl⟩ := mem_map.mp hσ
    change (τ ∘ e) x ≠ (τ ∘ e) y ∧ loss (32*B t K μ) n * ‖ψ (τ ∘ e)‖ ≤ t * ‖ψ ((τ ∘ e) ∘ e)‖
    rw [hi]
    exact ⟨by simpa [e,y] using (hS τ ht).1.symm,(hS τ ht).2⟩
  let U (b : Bool) := T.filter (fun σ => σ y = b)
  have hm (b : Bool) := oriented ht hh hh' hg hn x a b (U b) (fun σ hσ => by
    obtain ⟨hi,hj⟩ := mem_filter.mp hσ
    subst b
    exact ⟨(hT σ hi).1,rfl,(hT σ hi).2⟩)
  have he : (∑ σ ∈ U true, ‖ψ (σ ∘ e)‖^2) + (∑ σ ∈ U false, ‖ψ (σ ∘ e)‖^2) =
      ∑ σ ∈ S, ‖ψ σ‖^2 := by
    rw [show U false = T.filter (fun σ => ¬σ y = true) by simp [U],
      show U true = T.filter (fun σ => σ y = true) from rfl,sum_filter_add_sum_filter_not]
    unfold T
    rw [sum_map]
    exact sum_congr rfl fun σ _ => by
      change ‖ψ ((σ ∘ e) ∘ e)‖^2 = _
      rw [hi]
  rw [← he,mul_add]
  refine (add_le_add (hm true) (hm false)).trans_eq ?_
  ring

theorem exchange (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : InField t K μ h E L ψ) (hn : 0 < n)
    (x : Site L) (a : Bool) (S : Finset (Config (Site L))) :
    let D := 288*(|t|+|K|+|μ|+1)
    (∀ σ ∈ S, σ x ≠ σ (x + project L (step a)) ∧
      16*D*((n:ℝ)+1)^3*(2*n+1)*‖ψ (σ ∘ Equiv.swap x (x + project L (step a)))‖ ≤ t*‖ψ σ‖) →
    t * ∑ σ ∈ S, ‖ψ σ‖^2 ≤ 4*(2*n+1:ℝ)*D*((n:ℝ)+1)/4^n := by
  have hd : 288*(|t|+|K|+|μ|+1) = 32*B t K μ := by
    norm_num [B,Expansion.Index,Fintype.card_sum,Fintype.card_prod]
    ring
  dsimp only
  rw [hd]
  exact rare ht hh hh' (Upper.in_field.mp hg) hn x a S

end XY.Square.SwapTail
