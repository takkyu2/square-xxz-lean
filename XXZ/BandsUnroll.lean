module

public import XXZ.BandsTensor

/-!
# Bounds and decoding for the accumulated quadrature coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def Size (T : Chart) (c : ℤ) :=
  ∀ k < 4, ∀ i < 6, ∀ j < 6, |T k i j| ≤ c

theorem avg_small (hi : Within n I) (p : Tap) (hj : j < 6) :
    |avgInt n I p j| ≤ 2^162 := by
  have hh := hi.integral p (k:=(j:ℤ)) (by simpa using Nat.le_of_lt_succ hj)
  have hh' := line_bound (2^n) I p j
  have hb : |avgReal n I p j| ≤ 2 := by
    have ht := abs_le.mp hh
    have hp := abs_le.mp hh'
    rw [abs_le]
    constructor <;> linarith
  have hp : (0:ℝ) < avgDen := by unfold avgDen qBase precision; positivity
  rw [avgReal,Int.natAbs_natCast,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hb
  exact_mod_cast (hb.trans (show (2:ℝ)*avgDen ≤ 2^162 by norm_num [avgDen,qBase,precision]))

set_option exponentiation.threshold 512 in
theorem size_totals (hi : Within n I) (hj : Within n J) (Z : Tokens) :
    Size (totalsAt n I J Z) (2^417) := by
  intro k _ a ha b hb
  unfold totalsAt
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _ : Pin, ((2:ℤ)^88*2^162*2^162))
  · refine sum_le_sum fun p _ => ?_
    rw [abs_mul,abs_mul]
    have hv : |data (Z p) k| ≤ (2:ℤ)^88 := by
      have hh := data_bounded (Z p) k
      rw [abs_le]
      omega
    exact mul_le_mul (mul_le_mul hv (avg_small hi _ ha) (abs_nonneg _) (by positivity))
      (avg_small hj _ hb) (abs_nonneg _) (by positivity)
  · norm_num [Pin,Tap]

def unroll (z : ℤ) : Chart := fun k i j =>
  (raw 480 (z+(2:ℤ)^472*spaced 480 144).toNat (j*24+(i*4+k)):ℤ)-2^472

theorem recover {T : Chart} {z : ℤ} (ht : Size T (2^471)) (he : z = foldPrice T)
    (hk : k < 4) (hi : i < 6) (hj : j < 6) :
    unroll z k i j = T k i j := by
  have hh : ∀ t < 144, 0 ≤ lanes T t + (2:ℤ)^472 ∧ lanes T t + (2:ℤ)^472 < 2^480 := by
    intro t hh
    have hv : |lanes T t| ≤ 2^471 := ht _ (by omega) _ (by omega) _ (by omega)
    rw [abs_le] at hv
    omega
  rw [unroll,raw_eq,he,foldPrice,← form_const (by decide : 0 < 480),← form_add,
    Strip.Lanes.read hh (by omega : j*24+(i*4+k) < 144),add_sub_cancel_right,lanes,
    show (j*24+(i*4+k))%4=k by omega,show (j*24+(i*4+k))/4%6=i by omega,
    show (j*24+(i*4+k))/24=j by omega]

theorem Size.relax {T : Chart} {x y : ℤ} (hx : Size T x) (h : x ≤ y) : Size T y :=
  fun _ hk _ hi _ hj => (hx _ hk _ hi _ hj).trans h

end XY.Square.Bands.Ledger
