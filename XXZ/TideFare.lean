module

public import XXZ.TideWeight

/-!
# Every unit of displacement spends at least one unit of local step cost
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

theorem step_fare (ht : 1 ≤ (n:ℝ)*δ) (B : ℕ) (d : Dir) :
    (B:ℝ) ≤ factor δ d * (normBound n B d:ℝ) := by
  cases d with
  | none =>
    simp only [factor,normBound,rate,Int.cast_mul,Int.cast_natCast]
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) B)]
  | some _ => simp [factor,normBound,rate]

theorem Run.fare (h : Run n B ho u z l) (hd : 0 ≤ δ) (ht : 1 ≤ (n:ℝ)*δ) :
    (B:ℝ) ≤ value ho u z l (weight ho u δ) := by
  obtain ⟨d,hd'⟩ := h.flee
  have hx : (normBound n B d:ℝ) ≤ |(drift ho u z l d:ℝ)| := by exact_mod_cast hd'
  refine (step_fare ht B d).trans ((mul_le_mul_of_nonneg_left hx
    (factor_nn δ hd d)).trans ?_)
  rw [drift,Finset.sum_apply,Int.cast_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (factor_nn δ hd d)).trans ?_
  rw [Finset.mul_sum,value_sum]
  exact sum_le_sum fun i _ => weight_le ho u δ hd _ _

theorem Run.funded (h : Run n B ho u z l) (hd : 0 ≤ δ) (ht : 1 ≤ (n:ℝ)*δ)
    (hp : Sleet.Fits p n B) {F : Mark L N → ℝ}
    (hc : ∀ y, Region.Close p (loc p z) (loc p y) → weight ho u δ y ≤ F y) :
    (B:ℝ) ≤ value ho u z l F := by
  refine (h.fare hd ht).trans ?_
  rw [value_sum,value_sum]
  exact sum_le_sum fun _ hi => hc _ (h.local hp (mem_range.mp hi).le)

end XY.Square.Tide
