module

public import XXZ.SunComplete

/-!
# Variational reduction of the critical field to unit exchange
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {r h : ℝ}

theorem pressure_scale (hr : 0 < r) (t K h : ℝ) :
    pressure (r*t) (r*K) (r*h) = r*pressure t K h := by
  have he (ω : State) :
      densityEnergy (r*t) (r*K) (r*h) ω = r*densityEnergy t K h ω := by
    unfold densityEnergy; ring
  obtain ⟨ω,hω⟩ := ti_exists t K h
  have hw : Minimizes (r*t) (r*K) (r*h) ω := by
    refine ⟨hω.1,fun η hη => ?_⟩
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hω.2 η hη) hr.le
  have hx := he ω
  rw [hw.pressure,hω.pressure] at hx
  linarith

theorem width_scale (hr : 0 < r) (t K : ℝ) :
    r*width t K ≤ width (r*t) (r*K) := by
  rw [mul_comm,← le_div_iff₀ hr]
  refine csSup_le (s:=plateau t K) ⟨_,zero_plateau t K⟩ fun a ha => ?_
  rw [le_div_iff₀ hr]
  apply le_csSup (s:=plateau (r*t) (r*K)) ⟨_,plateau_bound _ _⟩
  refine ⟨mul_nonneg ha.1 hr.le,fun y hy => ?_⟩
  have hs : |y/r| ≤ a := by rwa [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  rw [show 2*(r*K)+y = r*(2*K+y/r) by field_simp,
    show 2*(r*K) = r*(2*K) by ring,pressure_scale hr,pressure_scale hr,ha.2 _ hs]
  field_simp

theorem normalize (ht : 0 < t) (K : ℝ) :
    width (1/2) (delta t K) ≤ width t K / J t := by
  have hJ : 0 < J t := by unfold J; positivity
  have hx := width_scale hJ (1/2) (delta t K)
  rw [delta,mul_div_cancel₀ _ hJ.ne',show J t*(1/2) = t by unfold J;ring,mul_comm] at hx
  exact (le_div_iff₀ hJ).mpr hx

end XY.Square.Ridge
