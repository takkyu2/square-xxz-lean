module

public import XXZ.WakeLoss

/-!
# Summable decrease of the required owner fraction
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

theorem need_step (he : 0 < e) (m : ℝ) (i : ℕ) :
    need m e i + span i*tolerance e i ≤ need m e (i+1) := by
  have hu : (span i:ℝ) ≤ strideR i := by unfold strideR; exact_mod_cast span_le i
  have ha := mul_le_mul_of_nonneg_right hu (allowance_pos he i).le
  have heq : strideR i * tolerance e i = (e/2^i)/65536 := by
    rw [tolerance,expr]
    field_simp
  rw [heq] at ha
  rw [need,need,pow_succ,← div_div]
  linarith [show (0:ℝ) ≤ e/2^i by positivity]

theorem need_hi (he : 0 < e) (m : ℝ) (i : ℕ) : need m e i ≤ m-17*e := by
  unfold need; linarith [show (0:ℝ) ≤ e/2^i by positivity]

end XY.Square.Wake
