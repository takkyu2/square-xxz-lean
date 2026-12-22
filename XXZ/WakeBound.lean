module

public import XXZ.WakeNeed

/-!
# Comparison with the logarithmic rate at the matching scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

theorem depth_bound (hl : 32 ≤ l) (i : ℕ) : depth l i ≤ 2^i*l := by
  induction i with
  | zero => simp [depth]
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (depth_step hl i).trans (Nat.mul_le_mul_left _ ih)

theorem sufficient_rate (hl : 32 ≤ l) (hi : l ≤ i) (h : k ≤ 4*depth l i) :
    scaleRate k ≤ rank i := by
  have hx : l ≤ 2^i := hi.trans (Nat.lt_two_pow_self).le
  have hb : (k:ℝ) ≤ 4*(2^i*(2:ℝ)^i) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ ((depth_bound hl i).trans (Nat.mul_le_mul_left _ hx)))
  have he := (pow_le_pow_right₀ (qone i) (by decide : (2:ℕ) ≤ 16)).trans (rank_big i)
  rw [expr] at he
  unfold scaleRate
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*i),one_le_pow₀
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)) (n:=2)]

end XY.Square.Wake
