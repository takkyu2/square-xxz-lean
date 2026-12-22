module

public import XXZ.SunLog

/-!
# Existence of a fixed finite coarse scale with all required margins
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

structure Large (K y : ℝ) (B j : ℕ) : Prop where
  cost : demand ≤ (2:ℝ)^j
  count : 729*demand + totalRate K ≤ scale B (2*j)
  entropy : 729*demand + 1 + Real.log (choices (scale B (2*j))) ≤ y*((2^j:ℕ):ℝ)/2

theorem large (K : ℝ) (B : ℕ) [NeZero B] (hy : 0 < y) :
    ∀ᶠ j : ℕ in atTop, Large K y B j := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have hb : (1:ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne B)
  filter_upwards [hp.eventually (eventually_ge_atTop demand),
    hp.eventually (eventually_ge_atTop (729*demand + totalRate K)),
    absorb hy (729*demand + 1 + Real.log 2 + 6*Real.log B)] with j hc hh he
  have hn : (2:ℝ)^j ≤ scale B (2*j) := by
    rw [scale_even];push_cast
    exact (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 2≠0)).trans
      (le_mul_of_one_le_right (by positivity) hb)
  have hg := log_choices ((one_le_pow₀ (by norm_num)).trans hn)
  rw [log_scale] at hg
  exact ⟨hc,hh.trans hn,by linarith⟩

variable {j : ℕ}

theorem Large.rate (h : Large K y B j) :
    demand ≤ 500*↑(2^j:ℕ) ∧ 500*↑(2^j:ℕ) ≤ 131072*(20000:ℝ)*2^(2*j) := by
  push_cast
  have hh : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  rw [mul_comm 2 j,pow_mul]
  constructor
  · linarith [h.cost]
  nlinarith

end XY.Square.Sun
