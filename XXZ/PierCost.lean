module

public import XXZ.PierGate

/-!
# Bounding the quadratic cost by the edge support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {S : Finset (Edge L)} {b : Edge L → ℝ}

def RangeOn (S : Finset (Edge L)) (a : ℝ) (b : Edge L → ℝ) :=
  ∀ e, |b e| ≤ if e ∈ S then a else 0

theorem RangeOn.le (h : RangeOn S a b) (ha : 0 ≤ a) (e : Edge L) : |b e| ≤ a := by
  have := h e
  split at this <;> linarith

theorem RangeOn.cost (h : RangeOn S a b) : ∑ e, (b e)^2 ≤ S.card * a^2 := by
  calc
    _ ≤ ∑ e : Edge L, if e ∈ S then a^2 else 0 := by
      refine sum_le_sum fun e _ => ?_
      rw [← sq_abs]
      have he := pow_le_pow_left₀ (abs_nonneg _) (h e) 2
      by_cases hx : e ∈ S <;> simpa [hx] using he
    _ = _ := by simp

theorem premium_le (h : RangeOn S a b) (hk : K ≤ 2) :
    premiumCost t K (fun e => 2*|b e|) ≤ 4*(S.card * a^2) := by
  rw [premiumCost,Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.cost (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  simp only [Fintype.sum_bool,Crown.rate,ite_true,Bool.false_eq_true,ite_false,
    mul_pow,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (b e))]

end XY.Square.Pier
