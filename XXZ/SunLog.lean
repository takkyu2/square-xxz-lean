module

public import XXZ.SunFour

/-!
# Absorbing the polynomial number of candidate turns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {j : ℕ}

theorem log_choices (hb : (1:ℝ) ≤ B) :
    Real.log (choices B) ≤ Real.log 2 + 6*Real.log B := by
  have h : ((choices B:ℕ):ℝ) ≤ 2*(B:ℝ)^6 := by
    rw [choices]; push_cast
    have hn := mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n:=4))
      (sq_nonneg (B:ℝ))
    linarith
  have hp : 0 < ((choices B:ℕ):ℝ) := by rw [choices]; push_cast; positivity
  refine (Real.log_le_log hp h).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num

theorem log_scale (B j : ℕ) [NeZero B] :
    Real.log (scale B (2*j)) = 2*Real.log ((2^j:ℕ):ℝ) + Real.log B := by
  have hb : (0:ℝ)<B := by exact_mod_cast NeZero.pos B
  rw [scale_even,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num

theorem absorb {y : ℝ} (hy : 0 < y) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C + 12*Real.log ((2^j:ℕ):ℝ) ≤ y*((2^j:ℕ):ℝ)/2 := by
  have hp : Tendsto (fun j : ℕ => ((2^j:ℕ):ℝ)) atTop atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  filter_upwards [(hp.const_mul_atTop hy).eventually
    (eventually_ge_atTop (4*(C-12*Real.log (y/48))))] with j hj
  have he := Real.log_le_sub_one_of_pos (show 0 < y/48*((2^j:ℕ):ℝ) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at he
  linarith

end XY.Square.Sun
