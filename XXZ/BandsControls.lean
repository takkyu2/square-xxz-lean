module

public import XXZ.BandsWidth

/-!
# Integer control coefficients on a common scale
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

def ctrlDen := 36*precision

def quarters (u : Tap → ℤ) : Tap → ℤ :=
  ![36*u 0,
    3*(-13*u 0+48*u 1-36*u 2+16*u 3-3*u 4),
    2*(13*u 0-64*u 1+120*u 2-64*u 3+13*u 4),
    3*(-3*u 0+16*u 1-36*u 2+48*u 3-13*u 4),
    36*u 4]

def ctrlInt (n I : ℕ) (i : Tap) (k : ℕ) := quarters (knotInt n I k) i
def ctrlReal (n I : ℕ) (i : Tap) (k : ℤ) := (ctrlInt n I i k.natAbs:ℝ)/ctrlDen

theorem quarters_eq (u : Tap → ℤ) (i : Tap) :
    (quarters u i : ℝ)/ctrlDen = polar (fun j => frac (u j)) i := by
  fin_cases i <;> norm_num [quarters,polar,frac,ctrlDen] <;> ring

theorem harm_natAbs (k : ℤ) (x : ℝ) : harm k.natAbs x = harm k x := by
  rw [Int.natCast_natAbs]
  rcases abs_choice k with e|e <;> rw [e]
  simp [harm]

theorem ctrl_bound (n I : ℕ) (i : Tap) (k : ℤ) (h : narrow (n+2) (k.natAbs*(I+1)*4)) :
    |control (2^n) I i k - ctrlReal n I i k| ≤ 16/10^27 := by
  unfold ctrlReal ctrlInt control
  rw [quarters_eq]
  have he (j : Tap) := knot_close h j
  simp only [harm_natAbs] at he
  exact (polar_error he i).trans (by norm_num)

end XY.Square.Bands
