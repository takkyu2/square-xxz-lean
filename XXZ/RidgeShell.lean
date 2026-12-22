module

public import XXZ.RidgeUnit

/-!
# The scale at which anisotropy times area lies between one and four
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {k : ℕ} {m e d : ℝ}

def Shell (d : ℝ) (k : ℕ) :=
  0 < d ∧ d ≤ 1 ∧ 1 ≤ d * ((2^k:ℕ):ℝ)^2 ∧ d * ((2^k:ℕ):ℝ)^2 ≤ 4

theorem dyadic_shell (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d < δ → ∃ k ≥ M, Shell d k := by
  let δ : ℝ := 1 / (2^M)^2
  have hh : 1 ≤ ((2:ℝ)^M)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hh' : δ ≤ 1 := div_le_one_of_le₀ hh (by positivity)
  refine ⟨δ,by unfold δ; positivity,hh',fun d hd hs => ?_⟩
  have h1 : ∃ k : ℕ, 1 ≤ d * ((2:ℝ)^k)^2 := by
    have hm := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2^2 by norm_num)).const_mul_atTop hd
    obtain ⟨k,hk⟩ := (hm.eventually (eventually_ge_atTop 1)).exists
    rw [← pow_mul,mul_comm 2 k,pow_mul] at hk
    exact ⟨k,hk⟩
  have hx := Nat.find_spec h1
  have hy : M < Nat.find h1 := by
    by_contra! hu
    have hz : d*((2:ℝ)^M)^2 < 1 := (lt_div_iff₀ (by positivity)).mp hs
    exact (not_lt_of_ge hx) (lt_of_le_of_lt (by gcongr; norm_num) hz)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h1 ≠ 0 by omega)
  have ha := Nat.find_min h1 (m:=k) (by omega)
  rw [hk] at hx hy
  refine ⟨k+1,hy.le,hd,(hs.le.trans hh'),?_,?_⟩
  · push_cast; exact hx
  push_cast
  rw [pow_succ (2:ℝ) k]
  linarith [not_le.mp ha]

end XY.Square.Ridge
