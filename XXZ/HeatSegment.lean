module

public import XXZ.WallCooling
public import XXZ.Edge

/-!
# Interpolating positive-temperature pressure with a zero-temperature endpoint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {t K μ ν h β r d a ρ : ℝ}

theorem energy_segment (ψ : Wave (Site L)) (t K μ ν r : ℝ) :
    energy t K (r*μ+(1-r)*ν) L ψ =
      r * energy t K μ L ψ + (1-r) * energy t K ν L ψ := by
  rw [← total_pure,← total_pure,← total_pure,total_chemical t K μ (r*μ+(1-r)*ν),
    total_chemical t K μ ν]
  ring

theorem box_segment (t K μ ν : ℝ) (hβ : 0 < β) (hr : 0 < r) (hu : r ≤ 1) (L : ℕ) :
    thermalPressure t K (r*μ+(1-r)*ν) β L ≤
      r * thermalPressure t K μ (β*r) L + (1-r) * boxPressure t K ν L := by
  let B := (r:ℂ) • hamiltonian t K μ L
  have hb : B.IsHermitian := by
    simp [B,Matrix.IsHermitian,Matrix.conjTranspose_smul,(hamiltonian_hermitian t K μ L).eq]
  have he (v : Wave (Site L)) (hv : mass v = 1) :
      (ev v B).re ≤ (ev v (hamiltonian t K (r*μ+(1-r)*ν) L)).re +
        (1-r) * boxPressure t K ν L * volume L := by
    unfold B
    rw [ev_smul,Complex.re_ofReal_mul]
    change r * energy t K μ L v ≤ energy t K (r*μ+(1-r)*ν) L v + _
    rw [energy_segment]
    linarith [mul_le_mul_of_nonneg_left (box_min_energy t K ν hv) (sub_nonneg.mpr hu)]
  have ha := Heat.compare (hamiltonian_hermitian t K (r*μ+(1-r)*ν) L) hb hβ he
  have hz : Heat.Z β B = Heat.Z (β*r) (hamiltonian t K μ L) := by
    unfold Heat.Z B
    rw [smul_smul,Complex.ofReal_mul,neg_mul]
  rw [hz,mul_comm β r] at ha
  change Real.log (Heat.Z β _) / (β*volume L) ≤
    r * (Real.log (Heat.Z (β*r) _) / (β*r*volume L)) + _
  have hv := volume_pos L
  field_simp
  linarith

theorem segment (t K μ ν : ℝ) (hβ : 0 < β) (hr : 0 < r) (hu : r ≤ 1) :
    heatPressure t K (r*μ+(1-r)*ν) β ≤
      r * heatPressure t K μ (β*r) + (1-r) * pressure t K ν :=
  le_of_tendsto_of_tendsto (Heat.heat_limit t K _ hβ)
    (((Heat.heat_limit t K μ (mul_pos hβ hr)).const_mul r).add
      ((box_pressure_limit t K ν).const_mul (1-r)))
    (Eventually.of_forall (box_segment t K μ ν hβ hr hu))

theorem exponential_excess (ht : 0 < t) (hk : 128*t ≤ K) (hβ : 0 < β)
    (hr : 0 < r) (hu : r < 1) (hh : |h| ≤ (1-r)*width t K) :
    β * (heatPressure t K (2*K+h) β - (pressure t K (2*K)+h/2)) ≤
      2 * Real.exp (-(β*r) * (K/2-32*t)) := by
  let d := h / (1-r)
  have hp := sub_pos.mpr hu
  have hd : |d| ≤ width t K := by
    unfold d
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact hh
  have he := segment t K (2*K) (2*K+d) hβ hr hu.le
  have ha : (1-r)*d = h := mul_div_cancel₀ _ hp.ne'
  rw [show r*(2*K)+(1-r)*(2*K+d) = 2*K+h by linarith,
    (plateau_exact t K d).mpr hd] at he
  have hc := center_cooling ht hk (mul_pos hβ hr)
  linarith [mul_le_mul_of_nonneg_left he hβ.le,congrArg (fun x => β*x) ha]

end XY.Square.Walls
