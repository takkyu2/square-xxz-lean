module

public import XXZ.MastReady

/-!
# Logarithmic costs at the fourth power of the fine width
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

theorem small {k : ℕ}
    (h : Real.log 8 + 12*Real.log ((2^k:ℕ):ℝ) ≤ s) :
    8*Real.exp (-s)*(8:ℝ)^(2*k+k) ≤ 1 := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]; norm_num
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at *
  rw [he] at h ⊢
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl]

theorem long {b : ℝ} (hb : 0 < b) (hB : 1 ≤ (B:ℝ)) (hd : 1 ≤ d*(B:ℝ)^2)
    (h : (2*charge s + Real.log 27+1+rate+27*C)/2 +
      12*Real.log B ≤ b*B/2) :
    Mast.enough b d s C (B^4) := by
  have he : (B:ℝ) ≤ d*((B^4:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact (le_self_pow₀ hB (by decide : (2:ℕ) ≠ 0)).trans
      (by linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (B:ℝ))])
  have hv := mul_le_mul_of_nonneg_left he hb.le
  have hp : price (B^4) = Real.log 27+20*Real.log B := by
    rw [price,Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow]
    norm_num
    ring
  unfold Mast.enough fee
  rw [hp]
  linarith [Real.log_nonneg hB]

end XY.Square.Mast
