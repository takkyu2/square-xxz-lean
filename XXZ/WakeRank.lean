module

public import XXZ.WakeSizes

/-!
# Growth of the target exponents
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

def strideR (i : ℕ) : ℝ := factor i
def rank : ℕ → ℝ
  | 0 => (2:ℝ)^256
  | i+1 => strideR i * rank i

theorem expr (i : ℕ) : strideR i = 65536*(2:ℝ)^i := by
  unfold strideR factor
  rw [pow_add]
  norm_num

theorem large (i : ℕ) : 65536 ≤ strideR i := by
  rw [expr]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)]

theorem qpos (i : ℕ) : 0 < strideR i := by linarith [large i]
theorem qone (i : ℕ) : 1 ≤ strideR i := by linarith [large i]

theorem rank_big (i : ℕ) : strideR i^16 ≤ rank i := by
  induction i with
  | zero => rw [rank,expr]; norm_num
  | succ i ih =>
    have he : strideR (i+1) = 2*strideR i := by rw [expr,expr,pow_succ];ring
    rw [he,mul_pow,rank]
    exact mul_le_mul (by norm_num; exact large i) ih (pow_nonneg (qpos _).le _) (qpos _).le

theorem at_least (i : ℕ) : 65536 ≤ rank i :=
  (large i).trans ((le_self_pow₀ (qone i) (by decide : (16:ℕ) ≠ 0)).trans (rank_big i))

theorem rpos (i : ℕ) : 0 < rank i := by linarith [at_least i]

end XY.Square.Wake
