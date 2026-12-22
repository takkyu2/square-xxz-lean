module

public import XXZ.TidePath

/-!
# The exact time displacement including both endpoints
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

variable (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) (i : ℕ)

def dur (δ : ℝ) := δ*(Crown.sign ho z.2:ℝ)

def value (f : Mark L N → ℝ) := amount (Coil.forward ho u) f z i

theorem value_sum (f : Mark L N → ℝ) :
    value ho u z i f = ∑ j ∈ range i, f (visit ho u z j) := rfl

theorem clock (δ : ℝ) :
    2*value ho u z i (fun y => dur ho y δ) =
      2*δ*(drift ho u z i none) + dur ho z δ - dur ho (visit ho u z i) δ := by
  induction i with
  | zero => simp [value_sum,drift_zero,visit_zero]
  | succ i ih =>
    have hh := (hop ho u (visit ho u z i)).clock
    have hc := congrArg (Int.cast (R:=ℝ)) hh
    push_cast at hc
    rw [value_sum,sum_range_succ,drift_succ,Pi.add_apply,Int.cast_add,visit_succ]
    rw [value_sum] at ih
    simp only [dur] at ih ⊢
    linear_combination ih - δ*hc

omit [NeZero N] in
theorem dur_abs (h : 0 ≤ δ) : |dur ho z δ| = δ := by
  unfold dur Crown.sign
  split <;> simp [abs_of_nonneg h]

end XY.Square.Tide
