module

public import XXZ.BandsInverse

/-!
# Folding either half of the mesh, including endpoints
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

theorem harm_reflect (i : ℤ) (x : ℝ) : harm i (2-x) = harm i x := by
  have hz : sin (i*(2*π)) = 0 := by
    have he := sin_sq_add_cos_sq (i*(2*π))
    rw [cos_int_mul_two_pi] at he
    nlinarith
  rw [harm,harm,show π * (2-x) * i = i * (2*π) - π*x*i by ring,cos_sub,
    cos_int_mul_two_pi,hz]
  ring

def fold (x : ℝ) := min x (2-x)

theorem harm_fold (i : ℤ) (x : ℝ) : harm i (fold x) = harm i x := by
  unfold fold
  rcases le_total x (2-x) with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he,harm_reflect]

theorem basis_fold (z : Cell) (x y : ℝ) :
    basis z (fold x) (fold y) = basis z x y := by simp only [basis,harm_fold]

theorem dispersion_fold (x y : ℝ) :
    dispersion (fold x) (fold y) = dispersion x y := by
  have he (u : ℝ) : cos (π * fold u) = cos (π * u) := by simpa [harm] using harm_fold 1 u
  rw [dispersion,he,he,dispersion]

theorem gap_bound (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x^2 + y^2 ≤ 1-dispersion x y := by
  have hh {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 2*u^2 ≤ 1-cos (π*u) := by
    have ht : u ≤ sin (π*u/2) := by
      have ha := mul_le_sin (by have := hu.1; positivity : 0 ≤ π*u/2)
        (by nlinarith [hu.2,pi_pos] : π*u/2 ≤ π/2)
      convert ha using 1
      field_simp
    have he := pow_le_pow_left₀ hu.1 ht 2
    have hc := cos_two_mul' (π*u/2)
    rw [show 2 * (π*u/2) = π*u by ring] at hc
    nlinarith only [hc,he,sin_sq_add_cos_sq (π*u/2)]
  unfold dispersion
  linarith only [hh hx,hh hy]

end XY.Square.Bands
