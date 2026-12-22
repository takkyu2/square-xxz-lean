module

public import XXZ.BandsBeta
public import XXZ.BandsSpline

/-!
# Polynomial exactness of weighted rational sampling formulas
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

abbrev Mark := Fin 17
def mark (j : Mark) := (j.val:ℝ)/16
def rule (u : Mark → ℝ) (f : ℝ → ℝ) := ∑ j, u j * f (mark j)
def ExactRule (i : Tap) (u : Mark → ℝ) :=
  ∑ j, |u j| ≤ 256 ∧ ∀ n < 17, rule u (fun x => x^n) = scale i n

theorem rule_bound {i : Tap} {u : Mark → ℝ} (hu : ExactRule i u) (hd : 0 ≤ d)
    (h : ∀ j, |f (mark j) - g (mark j)| ≤ d) : |rule u f - rule u g| ≤ 256*d := by
  simp only [rule,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j, |u j| * d := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hu.1 hd

theorem average_diff (i : Tap) (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x - g x| ≤ d) : |average i f - average i g| ≤ d := by
  have hq : Continuous (quart i) := by unfold quart; fun_prop
  have h := average_le i (hf.sub hg) hh
  simp only [average,integral01,Pi.sub_apply,mul_sub,
    intervalIntegral.integral_sub (f:=fun x => quart i x * f x) (g:=fun x => quart i x * g x)
      (a:=(0:ℝ)) (b:=1) (μ:=MeasureTheory.volume)
      ((hq.mul hf).intervalIntegrable ..) ((hq.mul hg).intervalIntegrable ..)] at h
  exact h

theorem ExactRule.monomial {i : Tap} {u : Mark → ℝ} (hu : ExactRule i u)
    (c : ℕ → ℝ) :
    average i (fun x => ∑ n ∈ range 17, c n*x^n) =
      rule u (fun x => ∑ n ∈ range 17, c n*x^n) := by
  have hq : Continuous (quart i) := by unfold quart; fun_prop
  have hi (n : ℕ) (_ : n ∈ range 17) :
      IntervalIntegrable (fun x => c n * (quart i x*x^n)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he (n : ℕ) (x : ℝ) : quart i x * (c n*x^n) = c n*(quart i x*x^n) := by ring
  simp only [average,integral01,rule,mul_sum,he,intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_const_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hh := (average_pow i n).trans (hu.2 n (mem_range.mp hn)).symm
  calc
    _ = c n * average i (fun x => x^n) := by unfold average integral01; ring
    _ = _ := by
      rw [hh,rule,mul_sum]
      exact sum_congr rfl fun j _ => by ring

end XY.Square.Bands
