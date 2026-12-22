module

public import XXZ.BandsTable
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivative bounds and a uniform Taylor remainder on a one-dimensional cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def cosine (a b x : ℝ) := cos (a+b*x)

theorem cosine_smooth (a b : ℝ) (k : WithTop ℕ∞) : ContDiff ℝ k (cosine a b) := by
  unfold cosine
  fun_prop

theorem cosine_deriv (a b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (cosine a b) x = b^n * iteratedDeriv n cos (a+b*x) := by
  have h : ContDiff ℝ (n:ℕ) (fun x => cos (a+x)) := by fun_prop
  change iteratedDeriv n (fun x => cos (a+b*x)) x = _
  rw [iteratedDeriv_comp_const_mul h,iteratedDeriv_comp_const_add]

theorem cosine_norm (a b : ℝ) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (cosine a b) x| ≤ |b|^n := by
  rw [cosine_deriv,abs_mul,abs_pow]
  apply mul_le_of_le_one_right (by positivity)
  rcases Nat.even_or_odd n with ⟨j,h⟩|⟨j,h⟩
  · rw [h,← two_mul,Real.iteratedDeriv_even_cos]
    simpa using abs_cos_le_one (a+b*x)
  rw [h,Real.iteratedDeriv_odd_cos]
  simpa using abs_sin_le_one (a+b*x)

def taylorLine (a b : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), b^k * iteratedDeriv k cos a / k.factorial * x^k

theorem taylorLine_error (a b : ℝ) (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |cosine a b x - taylorLine a b n x| ≤ |b|^(n+1)/n.factorial := by
  let I := Set.Icc (0:ℝ) 1
  have he {y : ℝ} (hy : y ∈ I) (k : ℕ) : iteratedDerivWithin k (cosine a b) I y =
      iteratedDeriv k (cosine a b) y :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (cosine_smooth a b _).contDiffAt hy
  have hh := taylor_mean_remainder_bound (n:=n) (cosine_smooth a b _).contDiffOn hx
    (C:=|b|^(n+1)) (fun y hy => by rw [he hy,Real.norm_eq_abs]; exact cosine_norm ..)
  have ht : taylorWithinEval (cosine a b) n I 0 x = taylorLine a b n x := by
    rw [taylor_within_apply,taylorLine]
    refine sum_congr rfl fun k _ => ?_
    rw [he (by simp [I]),cosine_deriv,smul_eq_mul,mul_zero,add_zero,sub_zero]
    ring
  rw [ht,sub_zero,Real.norm_eq_abs] at hh
  exact hh.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 hx.2)) (by positivity))

end XY.Square.Bands
