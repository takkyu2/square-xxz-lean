module

public import XXZ.BandsFifth

/-!
# Interpolation at five equispaced nodes in the quartic Bernstein basis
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

def polar (u : Tap → ℝ) : Tap → ℝ :=
  ![u 0,
    (-13*u 0+48*u 1-36*u 2+16*u 3-3*u 4)/12,
    (13*u 0-64*u 1+120*u 2-64*u 3+13*u 4)/18,
    (-3*u 0+16*u 1-36*u 2+48*u 3-13*u 4)/12,
    u 4]

theorem polar_hits (u : Tap → ℝ) (i : Tap) : casteljau (polar u) (knot i) = u i := by
  fin_cases i <;> norm_num [casteljau,polar,quart,Tap,Fin.sum_univ_succ,knot,Nat.choose] <;> ring

theorem polar_error {u v : Tap → ℝ} (hu : ∀ i, |u i - v i| ≤ d) (i : Tap) :
    |polar u i - polar v i| ≤ 16*d := by
  have h₀ := abs_le.mp (hu 0)
  have h₁ := abs_le.mp (hu 1)
  have h₂ := abs_le.mp (hu 2)
  have h₃ := abs_le.mp (hu 3)
  have h₄ := abs_le.mp (hu 4)
  fin_cases i <;> norm_num [polar,abs_le] <;> constructor <;>
    linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

theorem casteljau_error {u v : Tap → ℝ} (hu : ∀ i, |u i-v i| ≤ d)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : |casteljau u x-casteljau v x| ≤ d := by
  simp only [casteljau,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, quart i x * d := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (quart_pos hx i)]
      exact mul_le_mul_of_nonneg_left (hu i) (quart_pos hx i)
    _ = d := by rw [← sum_mul,quart_total,one_mul]

end XY.Square.Bands
