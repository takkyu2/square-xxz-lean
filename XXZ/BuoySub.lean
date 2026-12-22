module

public import XXZ.BuoyOne

/-!
# Expansion over the allowed subsets of one class
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

theorem exp_small (ha : 0 ≤ a) (hb : a ≤ 1) : Real.exp (a/2) ≤ 1+a := by
  have hn := Real.add_one_le_exp (-(a/2))
  rw [Real.exp_neg] at hn
  have hh : 1 ≤ (1+a)*((Real.exp (a/2))⁻¹) :=
    le_trans (show 1 ≤ (1+a)*(-(a/2)+1) by nlinarith) (mul_le_mul_of_nonneg_left hn (by positivity))
  rw [← div_eq_mul_inv] at hh
  exact (one_le_div (by positivity)).mp hh

theorem expand (S : Finset I) (ha : 0 < a) (hb : a ≤ 1) (hd : 0 < s) (he : s ≤ 1) :
    Real.exp (a/2*s*S.card) ≤ ∑ A ∈ S.powerset, (a*s)^A.card := by
  have hh : ∑ A ∈ S.powerset, (a*s)^A.card = ∏ _ ∈ S, (1+a*s) := by
    rw [prod_one_add]
    simp
  rw [hh,prod_const,mul_comm _ (S.card:ℝ),Real.exp_nat_mul,show a/2*s = a*s/2 by ring]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_small (by positivity)
    ((mul_le_of_le_one_right ha.le he).trans hb)) _

end XY.Square.Buoy
