module

public import XXZ.TideReturn

/-!
# Linear bound on signed duration up to first exit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : ℕ}

theorem time_bound (hn : 0 < n) (hb : 0 < B) (hd : 0 ≤ δ) (ht : (n:ℝ)*δ ≤ 2)
    (h : Run n B ho u z l) :
    |value ho u z l (fun y => dur ho y δ)| ≤ 4*B := by
  have hv := h.stay le_rfl none
  have hx : |(drift ho u z l none:ℝ)| ≤ (n:ℝ)*B := by
    simp only [normBound,rate] at hv
    exact_mod_cast hv
  have he := mul_le_mul_of_nonneg_left hx hd
  have hp := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) B)
  have hw : δ ≤ 2 := (le_mul_of_one_le_left hd
    (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))).trans ht
  have hc : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hq := clock ho u z l δ
  have ha := abs_le.mp (dur_abs ho z hd).le
  have hg := abs_le.mp (dur_abs ho (visit ho u z l) hd).le
  rw [← abs_of_nonneg hd] at he
  have hs := abs_le.mp ((abs_mul δ _).trans_le
    (show |δ| * |(drift ho u z l none:ℝ)| ≤ |δ| * ((n:ℝ)*B) from he))
  rw [abs_of_nonneg hd] at hs
  rw [abs_le]
  constructor <;> linarith

end XY.Square.Tide
