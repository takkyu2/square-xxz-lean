module

public import XXZ.IceFilm

/-!
# Shifted staggered sign tests against the same grand canonical trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

theorem slide_colors (ho : 2 ∣ L+3) (z : Mark L N) (u : Story L N) (F : Film L N → ℝ) :
    (∑ f : Component u → Bool, F (paint ho (spin z (color u f)))) =
      ∑ v, if Compatible (roll z u) v then F v else 0 := by
  rw [← Equiv.sum_comp (paint ho) (fun v => if Compatible (roll z u) v then F v else 0),
    ← Equiv.sum_comp (spin z) (fun v => if Compatible (roll z u) (paint ho v) then F (paint ho v) else 0)]
  simp_rw [valid_iff,legal]
  rw [← Finset.sum_filter]
  refine Fintype.sum_equiv (colors u) _ (fun v => F (paint ho (spin z v.val))) (fun _ => rfl)
    |>.trans ?_
  exact (Finset.sum_subtype (p:=Crown.Valid u) (univ.filter (Crown.Valid u))
    (fun v => by simp) (fun v => F (paint ho (spin z v)))).symm

theorem slide_weighted (ho : 2 ∣ L+3) (z : Mark L N) (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β)
    (F : Film L N → ℝ) (hf : ∀ v, 0 ≤ F v) :
    ∑ u : Story L N, Crown.weight t K β u *
      uniform (fun f => F (paint ho (spin z (color u f)))) ≤ ∑ v, cycle t K β v * F v := by
  have he (u : Story L N) : Crown.weight t K β u * uniform (fun f => F (paint ho (spin z (color u f)))) =
      ∑ v, (if Compatible (roll z u) v then Crown.price t K β (roll z u) else 0) * F v := by
    have hc : (Fintype.card (Component u → Bool):ℝ) = 2^pieces u := by
      simp [pieces,Nat.card_eq_fintype_card]
    rw [rolled_price,uniform,Crown.weight,hc,mul_assoc,mul_div_cancel₀ _ (by positivity),
      slide_colors ho z u F,Finset.mul_sum]
    simp only [mul_ite,ite_mul,zero_mul,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← Finset.sum_mul,Equiv.sum_comp (roll z) (fun u => if Compatible u v then Crown.price t K β u else 0)]
  exact mul_le_mul_of_nonneg_right (proto_le ht hk hp v) (hf v)

end XY.Square.Ice
