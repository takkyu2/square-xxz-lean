module

public import XXZ.BandsQuadrature

/-!
# Denominator clearing for the rational quadrature witnesses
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

def integerRule (i : Tap) (w : Mark → ℤ) (d : ℕ) :=
  0 < d ∧ ∑ j, |w j| ≤ 256*(d:ℤ) ∧ ∀ k : Mark,
    (∑ j, w j * (j.val:ℤ)^k.val) * (i.val+k.val+(4-i.val)+1).factorial =
    (d:ℤ)*16^k.val * (5*(Nat.choose 4 i:ℤ)* (i.val+k.val).factorial * (4-i.val).factorial)

def liftRule (w : Mark → ℤ) (d : ℕ) (j : Mark) := (w j:ℝ)/d

theorem exact_integer {i : Tap} {w : Mark → ℤ} {d : ℕ}
    (h : integerRule i w d) : ExactRule i (liftRule w d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast h.1
  constructor
  · simp only [liftRule,abs_div,abs_of_pos hd,← sum_div]
    rw [div_le_iff₀ hd]
    exact_mod_cast h.2.1
  intro n hn
  have ht : (∑ j, (w j:ℝ)*(j.val:ℝ)^n) * (i.val+n+(4-i.val)+1).factorial =
      (d:ℝ)*16^n * (5*(Nat.choose 4 i:ℝ)*(i.val+n).factorial*(4-i.val).factorial) := by
    exact_mod_cast h.2.2 ⟨n,hn⟩
  have he (j : Mark) : liftRule w d j * mark j ^ n =
      (w j:ℝ) * (j.val:ℝ)^n / ((d:ℝ)*16^n) := by rw [liftRule,mark,div_pow,div_mul_div_comm]
  simp only [rule,he,← sum_div,scale,betaRatio]
  have hp : (0:ℝ) < (i.val+n+(4-i.val)+1).factorial := by positivity
  field_simp
  linarith only [ht]

end XY.Square.Bands
