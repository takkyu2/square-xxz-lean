module

public import XXZ.BandsRolle

/-!
# Fifth derivative of a quartic with an interpolation remainder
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

def casteljau (c : Tap → ℝ) (x : ℝ) := ∑ i, quart i x * c i

def fifthPoly (a b c d e f x : ℝ) :=
  a*x^0 + b*x^1 + c*x^2 + d*x^3 + e*x^4 + f*x^5

theorem fifth_deriv (a b c d e f x : ℝ) :
    iteratedDeriv 5 (fifthPoly a b c d e f) x = 120*f := by
  unfold fifthPoly
  have hf (k : ℕ) : ContDiffAt ℝ (5:ℕ) (fun x : ℝ => x^k) x := by fun_prop
  have he (r : ℝ) (k : ℕ) : iteratedDeriv 5 (fun x : ℝ => r*x^k) x =
      r * (k.descFactorial 5 * x^(k-5)) := by
    rw [iteratedDeriv_const_mul r (hf k),iteratedDeriv_pow]
  repeat rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [he]
  norm_num [Nat.descFactorial]
  ring

def corrected (c : Tap → ℝ) (d x : ℝ) := casteljau c x + d * remainder x

theorem corrected_deriv (c : Tap → ℝ) (d x : ℝ) :
    iteratedDeriv 5 (corrected c d) x = 120*d := by
  have he : corrected c d =
      fifthPoly (c 0) (4*(c 1-c 0)+d*3/32) (6*(c 0-2*c 1+c 2)-d*25/32)
      (4*(-c 0+3*c 1-3*c 2+c 3)+d*35/16) (c 0-4*c 1+6*c 2-4*c 3+c 4-d*5/2) d := by
    funext x
    norm_num [corrected,casteljau,quart,Tap,Fin.sum_univ_succ,Nat.choose,remainder,fifthPoly]
    ring
  rw [he,fifth_deriv]

theorem corrected_smooth (c : Tap → ℝ) (d : ℝ) : ContDiff ℝ (5:ℕ) (corrected c d) := by
  unfold corrected casteljau quart remainder
  fun_prop

end XY.Square.Bands
