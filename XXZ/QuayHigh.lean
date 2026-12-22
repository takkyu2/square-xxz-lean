module

public import XXZ.QuayBudget

/-!
# Uniform numerical slack between the fine and intermediate widths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

def High (e : ℝ) (k l : ℕ) := 10^12*((k:ℝ)+1) ≤ e^2*(5/4)^l

theorem high (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop, ∀ k ≤ 4*l, High e k l := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<5/4)).const_mul
    (5*10^12)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 1,hh.eventually (ge_mem_nhds (by positivity : (0:ℝ)<e^2))]
    with l hl ht
  intro k hk
  rw [pow_one,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  have ha : (k:ℝ) ≤ 4*l := by exact_mod_cast hk
  have hb : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  unfold High
  linarith

variable {l : ℕ}
theorem High.test (he : High e k l) (hb : 2^l ≤ B) (hj : j ≤ 3*l) :
    10^12*((k:ℝ)+1) ≤ (tol e j)^2*B := by
  have hs : (5/4:ℝ)^l ≤ ((15/16:ℝ)^j)^2*B := by
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4)
      (by norm_num : (5/4:ℝ) ≤ ((15/16)^3)^2*2) l).trans ?_
    rw [mul_pow,← pow_mul,mul_comm 2 l,pow_mul,← pow_mul (15/16:ℝ) 3 l]
    have he' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) hj
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) he' 2) (by exact_mod_cast hb)
      (by positivity) (by positivity)
  refine he.trans ((mul_le_mul_of_nonneg_left hs (sq_nonneg e)).trans_eq ?_)
  rw [tol,mul_pow,mul_assoc]

end XY.Square.Quay
