module

public import XXZ.HeatSegment

/-!
# Exponential tangent concentration at every interior point of the maximal plateau
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {t K μ ν h β r d a ρ : ℝ}

theorem tangent_side (ht : 0 < t) (hk : 128*t ≤ K) (hβ : 0 < β)
    (hr : 0 < r) (hu : r < 1) (hh : |h| < width t K)
    (hp : |h+d| ≤ (1-r)*width t K) (hρ : HeatTangent t K (2*K+h) β ρ) :
    β * d * (ρ-1/2) ≤ 2 * Real.exp (-(β*r) * (K/2-32*t)) := by
  have he := exponential_excess ht hk hβ hr hu hp
  have hc := (Heat.cold_limit t K (2*K+h) hβ).1
  rw [inside_width hh] at hc
  have hf := hρ (2*K+(h+d))
  linarith [mul_le_mul_of_nonneg_left hf hβ.le,mul_le_mul_of_nonneg_left hc hβ.le]

theorem concentration (ht : 0 < t) (hk : 128*t ≤ K) (hβ : 0 < β)
    (hh : |h| < width t K) (hρ : HeatTangent t K (2*K+h) β ρ) :
    β * (width t K - |h|) * |ρ-1/2| ≤
      4 * Real.exp (-(β * ((width t K - |h|)/(2*width t K))) * (K/2-32*t)) := by
  let a := (width t K - |h|)/2
  let r := (width t K - |h|)/(2*width t K)
  have hw := lt_of_le_of_lt (abs_nonneg h) hh
  have ha : 0 < a := half_pos (sub_pos.mpr hh)
  have hr : 0 < r := div_pos (sub_pos.mpr hh) (by positivity)
  have hu : r < 1 := by
    unfold r
    rw [div_lt_one (by positivity)]
    linarith [abs_nonneg h]
  have he : (1-r)*width t K = |h|+a := by
    unfold r a
    field_simp
    ring
  have hb (d : ℝ) (hd : |d| = a) := tangent_side ht hk hβ hr hu hh
    ((abs_add_le h d).trans (by rw [hd,he])) hρ
  change _ ≤ 4 * Real.exp (-(β*r) * (K/2-32*t))
  rw [show width t K - |h| = 2*a by unfold a; ring]
  rcases le_total 0 (ρ-1/2) with h|h
  · rw [abs_of_nonneg h]
    linarith [hb a (abs_of_pos ha)]
  · rw [abs_of_nonpos h]
    linarith [hb (-a) ((abs_neg _).trans (abs_of_pos ha))]

end XY.Square.Walls
