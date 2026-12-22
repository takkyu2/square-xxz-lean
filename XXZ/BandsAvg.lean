module

public import XXZ.BandsWidth

/-!
# An integer numerator for the normalized harmonic integral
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

def qBase : ℕ := 285848166854250
def qFactor : Tap → ℕ := ![1,2,3,2,1]
def avgDen := qBase*precision

def avgInt (n I : ℕ) (i : Tap) (k : ℕ) :=
  (qFactor i : ℤ) * ∑ j, qNumer i j * markInt n I k j

def avgReal (n I : ℕ) (i : Tap) (k : ℤ) := (avgInt n I i k.natAbs:ℝ)/avgDen

theorem qBase_eq (i : Tap) : qBase = qFactor i * qDenom i := by
  fin_cases i <;> decide

theorem avgInt_eq (n I k : ℕ) (i : Tap) :
    (avgInt n I i k:ℝ)/avgDen =
      ∑ j, liftRule (qNumer i) (qDenom i) j * frac (markInt n I k j) := by
  have hu : (qFactor i:ℝ) ≠ 0 := by fin_cases i <;> norm_num [qFactor]
  rw [avgInt,avgDen,qBase_eq i]
  push_cast
  simp only [liftRule,frac,div_mul_div_comm,← sum_div]
  rw [mul_assoc,mul_div_mul_left _ _ hu]

theorem avg_bound (n I k : ℕ) (i : Tap) (hn : 6 ≤ n) (hk : k ≤ 5)
    (h : narrow (n+4) (k*(I+1)*16)) :
    |line (2^n) I i k - (avgInt n I i k:ℝ)/avgDen| ≤ 2/10^21 := by
  have hm : 64 ≤ 2^n := le_trans (by decide : 64 ≤ 2^6) (Nat.pow_le_pow_right (by decide) hn)
  have hh := (qExact i).line (k:=k) hm (by simpa using hk) I
  have he (j : Mark) := mark_close h j
  have hu := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (he j)
      (abs_nonneg (liftRule (qNumer i) (qDenom i) j))
  rw [← sum_mul] at hu
  rw [avgInt_eq]
  apply (abs_sub_le _ (∑ j, liftRule (qNumer i) (qDenom i) j *
    harm k (stretch (2^n) I (mark j))) _).trans
  rw [← sum_sub_distrib]
  have hh' := abs_sum_le_sum_abs (fun j => liftRule (qNumer i) (qDenom i) j * harm k (stretch (2^n) I (mark j)) -
      liftRule (qNumer i) (qDenom i) j * frac (markInt n I k j)) univ
  simp only [← mul_sub,abs_mul] at hh' ⊢
  linarith only [hh,hh',hu,(qExact i).1]

end XY.Square.Bands
