module

public import XXZ.WakeRank

/-!
# Numerical conditions for the crowded cell bound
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

theorem sq (i : ℕ) : (2:ℝ)^(span i) = (strideR i)^2 := by
  unfold strideR; exact_mod_cast powers i

theorem cb (i : ℕ) : (8:ℝ)^(span i) = (strideR i)^6 := by
  rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul,mul_comm 3,pow_mul,sq,← pow_mul]

theorem entropy (i : ℕ) : 16*(8:ℝ)^(span i) ≤ rank i := by
  rw [cb]
  refine le_trans ?_ (rank_big i)
  rw [show (16:ℕ) = 10+6 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right ((show 16 ≤ strideR i by linarith [large i]).trans
    (le_self_pow₀ (qone i) (by decide))) (pow_nonneg (qpos _).le _)

def limit (i : ℕ) := 512*factor i

theorem allowance (i : ℕ) : 100*rank (i+1)+1 ≤ rank i/2*(limit i) := by
  have hh := at_least (i+1)
  rw [rank] at hh ⊢
  unfold limit
  rw [Nat.cast_mul,Nat.cast_ofNat,← show strideR i = (factor i:ℝ) from rfl]
  linarith

end XY.Square.Wake
