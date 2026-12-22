module

public import XXZ.QuayPrice

/-!
# Rates for a change of component proportion down to the intermediate length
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

def tol (e : ℝ) (j : ℕ) := e*(15/16:ℝ)^j

def credit (e : ℝ) := e^2/10^14

def tiny (k : ℕ) := Real.exp (-(24*(k:ℝ)))

theorem cover (k : ℕ) : tiny k * 8^(4*k) ≤ 1 := by
  have hh : (8:ℝ) ≤ Real.exp 6 := by
    have ht := Real.add_one_le_exp (3:ℝ)
    rw [show (6:ℝ) = 3+3 by norm_num,Real.exp_add]
    nlinarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh (4*k))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem payout (hd : d*(2*(2:ℝ)^j*B)^2 ≤ 4) :
    credit e*(2*(2:ℝ)^j)*(8*(d*B^3)) ≤ Kite.rate B (tol e j)/2 := by
  have hp : 0 < (2:ℝ)^j := by positivity
  have hh : 1 ≤ (2:ℝ)^j*((15/16:ℝ)^j)^2 := by
    rw [← pow_mul,mul_comm j 2,pow_mul,← mul_pow]
    exact one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_left _ hp
  unfold credit Kite.rate tol
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ e^2*B by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ e^2*B by positivity),show 0 ≤ e^2*B by positivity]

end XY.Square.Quay
