module

public import XXZ.BandsRounded

/-!
# The explicit six-harmonic charge and its interval width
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

def Cubic.margin (p : Cubic) := (|p.c₀|+|p.c₁|+|p.c₂|+|p.c₃|)*(5/10^21)

theorem Cubic.safe {h h' : Harmonics} (p : Cubic)
    (hh : ∀ z, Boxed 5 z → |h z-h' z| ≤ 5/10^21) :
    p.charge h ≤ p.charge h' + p.margin := by
  have he (z : Cell) (hz : Boxed 5 z) := abs_le.mp (hh z hz)
  have h₂ : |second h - second h'| ≤ 5/10^21 := by
    rw [abs_le,second,second]
    constructor <;> linarith only [he (0,0) (by unfold Boxed; decide),
      he (2,0) (by unfold Boxed; decide),he (1,1) (by unfold Boxed; decide)]
  have h₃ : |third h - third h'| ≤ 5/10^21 := by
    rw [abs_le,third,third]
    constructor <;> linarith only [he (1,0) (by unfold Boxed; decide),
      he (3,0) (by unfold Boxed; decide),he (2,1) (by unfold Boxed; decide)]
  have hu (a : ℝ) {b c : ℝ} (hv : |b-c| ≤ 5/10^21) : a*b-a*c ≤ |a| * (5/10^21) := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  simp only [charge,LinearMap.coe_mk,AddHom.coe_mk,margin]
  linarith only [hu p.c₀ (hh (0,0) (by unfold Boxed; decide)),
    hu p.c₁ (hh (1,0) (by unfold Boxed; decide)),hu p.c₂ h₂,hu p.c₃ h₃]

end XY.Square.Bands
