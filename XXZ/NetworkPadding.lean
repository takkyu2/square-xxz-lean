module

public import XXZ.NetworkPush

/-!
# Monotone control of vanishing auxiliary pins
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

def pad (X : κ → ℝ) (t : ℝ) := fun i => X i + t

def gain (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) :=
  Sources.price d J X Y - ∑ i, X i

theorem pad_price (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (X Y : κ → ℝ) (ht : 0 ≤ t) :
    gain d J X Y - 2 * (Fintype.card κ : ℝ) * t ≤ gain d J (pad X t) Y ∧
      gain d J (pad X t) Y ≤ gain d J X Y := by
  have hh (Z : κ → ℝ) :
      |fee d J Z Y (pad X t) Y - fee d J Z Y X Y| ≤ Fintype.card κ * t := by
    rw [fee,fee,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro i _
    have hs := unit_bound d J Z Y i
    have ha : |Sources.longitudinal d J Z Y i| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      nlinarith [sq_nonneg (Sources.transverse d J Z Y i)]
    rw [add_sub_add_right_eq_sub,← sub_mul,pad,add_sub_cancel_left,abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht ha
  have h₁ := support d J hm X Y (pad X t) Y
  have h₂ := support d J hm (pad X t) Y X Y
  have he : ∑ i, pad X t i = ∑ i, X i + (Fintype.card κ:ℝ)*t := by
    simp [pad,sum_add_distrib]
  rw [gain,gain,he]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp (hh X)).1,(abs_le.mp (hh (pad X t))).2]

omit [Fintype κ] in
theorem push_pad (f : τ → κ) {A : τ → ℝ} (hA : Interior A) (ht : 0 < t) :
    Interior (pad (push f A) t) := fun i => add_pos_of_nonneg_of_pos (push_nonneg f hA i) ht

theorem push_gain (d : Regime U p) (J : Marks d κ) (f : τ → κ) (A B : τ → ℝ) (x : ℝ) :
    gain d J (push f A) (x • push f B) = gain d (fun i => J i ∘ f) A (x • B) := by
  rw [gain,gain,← push_smul,push_price,push_sum]

theorem pad_form (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (f : τ → κ) {A : τ → ℝ} (hA : Interior A) (B : τ → ℝ) (ht : 0 < t) :
    form d J (push_pad f hA ht) (push f B) ≤ form d (fun i => J i ∘ f) hA B := by
  refine le_of_tendsto_of_tendsto (h.quadratic J hm _ _) (h.quadratic _ hm _ _) ?_
  filter_upwards with x
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pad_price d J hm _ _ ht.le).2.trans_eq (push_gain d J f A B x)

end XY.Square.Network
