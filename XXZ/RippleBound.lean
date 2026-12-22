module

public import XXZ.RippleSlice

/-!
# Factorial bounds uniform in the strip width
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Matrix Expansion Rill Jet
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}

theorem subunit_bound (hr : ∀ u, ‖r u‖ ≤ 1) (hc : Expansion.Within D c) (hK : 0 ≤ K)
    (hf : ∀ v, List.length v ≤ 5 → ‖f v‖ ≤ K) (z : Cell × Bool) :
    ‖subunit c r f z‖ ≤ 8*D*K := by
  rw [show 8*D*K = D*(8*K) by ring]
  apply hc.sum_le (by positivity)
  intro i
  apply le_trans (norm_sum_le _ _)
  have he := (Expansion.small i).2
  have hs : (↑(Expansion.support i).card:ℝ) ≤ 4 := by exact_mod_cast he
  calc
    _ ≤ ∑ _ ∈ Expansion.support i, (K+K) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hr _)).trans
      refine (norm_sub_le ..).trans (add_le_add (hf _ ?_) (hf _ ?_))
      all_goals
        simp only [List.length_append,List.length_cons,List.length_nil]
        have := len_hit z.1 i a
        omega
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hs hK]

theorem slice_bound (hr : ∀ u, ‖r u‖ ≤ 1) (hc : Expansion.Within D c) (hK : 0 ≤ K) (w : Word Cell)
    (hf : ∀ v, List.length v ≤ w.length+4 → ‖f v‖ ≤ K) :
    ‖slice c r f w‖ ≤ (w.length:ℝ)*(8*D)*K := by
  induction w generalizing f with
  | nil => simp [slice]
  | cons z w ih =>
    rw [slice,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply le_trans (norm_add_le _ _)
    rw [show ((w.length:ℝ)+1)*(8*D)*K = 8*D*K+w.length*(8*D)*K by ring]
    refine add_le_add (subunit_bound hr hc hK ?_ z) (ih ?_)
    · intro v hv
      apply hf
      rw [List.length_append,List.length_cons]
      omega
    intro v hv
    apply hf
    simp only [List.length_cons]
    omega

theorem increase (hr : ∀ u, ‖r u‖ ≤ 1) (hc : Expansion.Within D c) (hD : 0 < D) (hK : 0 ≤ K) (n : ℕ)
    (hf : ∀ v, List.length v ≤ 4*(n+2) → ‖f v‖ ≤ K) (w : Word Cell)
    (hw : w.length ≤ 4*(n+1)) :
    ‖slice c r f w‖ ≤ (32*D)*((n:ℝ)+1)*K := by
  have hh : (w.length:ℝ) ≤ 4*((n:ℝ)+1) := by exact_mod_cast hw
  apply (slice_bound hr hc hK w fun v hv => hf v (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ hK
  linarith only [mul_le_mul_of_nonneg_right hh hD.le]

theorem entry_bound (hr : ∀ u, ‖r u‖ ≤ 1) (hc : Expansion.Within D c) (hd : Expansion.Within D d) (hD : 0 < D)
    (hf : ∀ v, ‖f v‖ ≤ 1) (n : ℕ) : (entry c d n f r).re/2 ≤ 32*D^2 * grow (64*D) n := by
  have hb (i : Index) : ‖(Expansion.layer c)^[n] (slice d r f) (Expansion.shape i)‖ ≤ grow (32*D) (n+1) := by
    rw [grow_succ]
    apply hc.iter_bound hD (by positivity) _ _ _ (Expansion.small i).1
    intro w hw
    simpa only [mul_one] using increase hr hd hD zero_le_one n (fun v _ => hf v) w hw
  have hh := hd.sum_le (by unfold grow; positivity) _ hb
  have hu := grow_add (show 0 ≤ 32*D by positivity) n 1
  rw [show 2*(32*D)=64*D by ring,show grow (64*D) 1 = 64*D by simp [grow]] at hu
  unfold entry
  apply le_trans (div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans hh) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hu hD.le]

end XY.Square.Ripple
