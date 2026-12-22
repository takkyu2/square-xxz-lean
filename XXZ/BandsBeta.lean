module

public import XXZ.BandsTaylor

/-!
# Exact one-dimensional averages against each quartic Bernstein weight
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

def betaRatio (n k : ℕ) := (n.factorial:ℝ)*k.factorial/(n+k+1).factorial

theorem beta_step (n k : ℕ) :
    betaRatio n (k+1) = betaRatio n k - betaRatio (n+1) k := by
  unfold betaRatio
  rw [show n+1+k+1=n+k+1+1 by omega,show n+(k+1)+1=n+k+1+1 by omega]
  rw [Nat.factorial_succ (n+k+1),Nat.factorial_succ n,Nat.factorial_succ k]
  push_cast
  have h : ((n+k+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
  ring

theorem beta_integral (n k : ℕ) :
    (∫ x in (0:ℝ)..1, x^n*(1-x)^k) = betaRatio n k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,mul_one,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
      betaRatio,Nat.add_zero,Nat.factorial_zero,Nat.cast_one,Nat.factorial_succ]
    have h : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    push_cast
    field_simp
  | succ k ih =>
    have he (x : ℝ) : x^n*(1-x)^(k+1) = x^n*(1-x)^k - x^(n+1)*(1-x)^k := by ring
    simp only [he]
    rw [intervalIntegral.integral_sub,ih,ih,beta_step]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def average (i : Tap) (f : ℝ → ℝ) := 5 * integral01 (fun x => quart i x * f x)

def scale (i : Tap) (n : ℕ) :=
  5 * ((Nat.choose 4 i:ℝ) * betaRatio (i.val+n) (4-i.val))

theorem average_pow (i : Tap) (n : ℕ) : average i (fun x => x^n) = scale i n := by
  have he (x : ℝ) : quart i x*x^n = (Nat.choose 4 i:ℝ)*(x^(i.val+n)*(1-x)^(4-i.val)) := by
    rw [quart,pow_add]
    ring
  simp only [average,integral01,he,intervalIntegral.integral_const_mul,beta_integral,scale]

theorem average_one (i : Tap) : average i (fun _ => 1) = 1 := by
  simpa only [pow_zero] using (average_pow i 0).trans
    (show scale i 0 = 1 by fin_cases i <;> norm_num [scale,betaRatio,Nat.factorial,Nat.choose])

theorem average_const (i : Tap) (a : ℝ) : average i (fun _ => a) = a := by
  have h := average_one i
  simp only [average,integral01,mul_one] at h
  rw [average,integral01,intervalIntegral.integral_mul_const,← mul_assoc,h,one_mul]

theorem average_mono (i : Tap) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x) : average i f ≤ average i g := by
  have hh : Continuous (quart i) := by unfold quart; fun_prop
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    ((hh.mul hf).intervalIntegrable ..) ((hh.mul hg).intervalIntegrable ..)
    (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (quart_pos hx i))) (by norm_num)

theorem average_le (i : Tap) (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x| ≤ a) : |average i f| ≤ a := by
  rw [abs_le,← average_const i (-a)]
  exact ⟨average_mono i continuous_const hf (fun x hx => (abs_le.mp (h x hx)).1),
    (average_mono i hf continuous_const (fun x hx => (abs_le.mp (h x hx)).2)).trans_eq
      (average_const i a)⟩

end XY.Square.Bands
