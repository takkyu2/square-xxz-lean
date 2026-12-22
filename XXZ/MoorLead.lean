module

public import XXZ.MoorBase

/-!
# Limits of the logarithmic costs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

theorem lead {e : ℝ} (he : 0 < e) (x y : ℝ) :
    ∀ᶠ l : ℕ in atTop, x+y*Real.log ((2^l:ℕ):ℝ) ≤ e*((2^l:ℕ):ℝ) := by
  have h₀ := (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)).const_mul x
  have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).const_mul
    (y*Real.log 2)
  have h := h₀.add h₁
  rw [mul_zero,mul_zero,add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds he)] with l hl
  simp only [pow_zero,pow_one,← mul_div_assoc,← add_div] at hl
  rw [div_le_iff₀ (by positivity)] at hl
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  linarith

theorem top : Tendsto (fun l : ℕ => Real.log ((2^l:ℕ):ℝ)) atTop atTop := by
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

end XY.Square.Moor
