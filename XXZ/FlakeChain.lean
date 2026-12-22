module

public import XXZ.FlakeSpan

/-!
# A common rate after the choice of the smallest box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

variable {k l : ℕ} {b : ℝ}

structure Chain (γ ε b : ℝ) (R : ℕ) : Prop where
  gamma : 0 < γ
  eps : 0 < ε
  start : 4 ≤ γ*ε^2*(R+3:ℕ)
  stop : 4*b ≤ γ*ε^2

def rate (b : ℝ) (B : ℕ) := b/B^2

theorem Chain.stage (p : Chain γ ε b R) (h : k ≤ l) :
    Scale γ ε (rate b (side R l)) (side R k) (tol ε l k) := by
  have hg := p.gamma
  have he := p.eps
  have hn : 0 < (side R l:ℝ) := by exact_mod_cast NeZero.pos _
  refine ⟨by exact_mod_cast (show 1 ≤ side R k from Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)),tol_pos he k l,tol_cap he k l,?_,?_⟩
  · rw [mul_assoc]
    exact p.start.trans (by rw [mul_assoc γ]; exact mul_le_mul_of_nonneg_left (tol_small he k l R) hg.le)
  have hh := pow_le_pow_left₀ (by positivity) (tol_large he h R) 2
  have hs : 4*b*(side R k:ℝ)^2 ≤ γ*tol ε l k^2*(side R l:ℝ)^2 := by
    linear_combination (side R k:ℝ)^2*p.stop + γ*hh
  rw [rate,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact hs

end XY.Square.Sleet
