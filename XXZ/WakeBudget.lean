module

public import XXZ.WakeCounts

/-!
# A single initial size pays for all subsequent deviations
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

def big (l : ℕ) (e : ℝ) := 10^14*(rank 0)^2 ≤ e^2*radius l 0

theorem funds (h : big l e) (i : ℕ) : 10^14*(rank i)^2 ≤ e^2*radius l i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [rank,radius_next,Dawn.scale,mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sq]
    linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg (strideR i))]

def tolerance (e : ℝ) (i : ℕ) := e/(strideR i)^2

theorem allowance_pos (he : 0 < e) (i : ℕ) : 0 < tolerance e i := by
  have := qpos i; unfold tolerance; positivity

theorem allowance_lt (he : e ≤ 1) (i : ℕ) : tolerance e i ≤ 1 :=
  (div_le_one (by have := qpos i; positivity : 0 < strideR i ^ 2)).mpr
    (he.trans (one_le_pow₀ (qone i)))

theorem sufficient (h : big l e) (hi : radius l i ≤ B) :
    100*rank (i+1)*8^(span i+1) ≤ Kite.rate B (tolerance e i) := by
  have ha : strideR i^11 ≤ rank i :=
    (pow_le_pow_right₀ (qone i) (by decide : (11:ℕ) ≤ 16)).trans (rank_big i)
  have hb := (funds h i).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi) (sq_nonneg e))
  rw [rank,pow_succ,cb,Kite.rate,tolerance]
  have hx := qpos i
  field_simp
  linarith only [hb,mul_le_mul_of_nonneg_right ha (rpos i).le,sq_nonneg (rank i)]

end XY.Square.Wake
