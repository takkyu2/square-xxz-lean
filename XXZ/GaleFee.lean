module

public import XXZ.GaleWish

/-!
# Uniform upper bound for the price of each reserve
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {z Q H : ℕ}

omit [NeZero N] in
theorem quantity (hp : Sleet.Fits p n B) (h : p.t.width=z*(Q*H))
    (f : Scheme p Q) (j : p.Blocks) : (program h f j).card ≤ z*(B^2*2) := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,label_card hp]

omit [NeZero N] in
theorem total_used (hp : Sleet.Fits p n B) (h : p.t.width=z*(Q*H))
    (f : Scheme p Q) (j : p.Blocks) : (used (program h f j)).card ≤ z*(B^2*2)*H := by
  have hy (w : Wish L N) (hw : w ∈ program h f j) :
      (w.1 ×ˢ ({w.2} : Finset (Record L))).card ≤ H := by
    rw [card_product,card_singleton,mul_one,length hw]
  refine card_biUnion_le.trans ((sum_le_sum hy).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (quantity hp h f j)

omit [NeZero N] in
theorem cap_fee (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (hp : Sleet.Fits p n B) (h : p.t.width=z*(Q*H)) (f : Scheme p Q) (j : p.Blocks) :
    Harbor.fee t K δ (used (program h f j)) ≤ z*((B:ℝ)^2*2)*H*(2*(δ*K)) := by
  have hK := lt_trans (by positivity : 0 < 2*t) hk
  refine (sum_le_sum (g:=fun _ => 2*(δ*K)) (fun v _ => ?_)).trans ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rate_upper ht hk v.2) hd.le) (by norm_num : (0:ℝ) ≤ 2)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast total_used hp h f j

end XY.Square.Gale
