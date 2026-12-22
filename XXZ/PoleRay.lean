module

public import XXZ.PoleReflect
public import XXZ.Compression
public import XXZ.Carriage

/-!
# Simplicity at the centered chemical potential on even repulsive boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument Momentum Pulse.Axis

variable {L : ℕ} {t K u : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}

theorem at_half (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) {σ} (hs : ψ σ ≠ 0) :
    (countBits σ : ℝ) = volume L/2 := by
  let m := countBits σ
  have hv : sector m ψ σ ≠ 0 := by simpa [sector,m] using hs
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos_at hv)
  have he : AtEnergy t K (2*K) (energy t K (2*K) L ψ) L (z • sector m ψ) := by
    rw [AtEnergy,mulVec_smul,show _ *ᵥ sector m ψ = _ from hg.sector_eigen m,smul_comm]
  have hc := (hg.iff_eigen _).mpr he
  rw [hz,mul_one] at hc
  have hd := gap ht.le hk hl m _ ((sector_count m ψ).smul z) hz
  rw [hg.pressure,neg_div,neg_neg,div_mul_cancel₀ _ (volume_pos L).ne',hc] at hd
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  exact nonpos_of_mul_nonpos_right (by linarith only [hd] :
    4*K/volume L*|(m:ℝ)-volume L/2| ≤ 0) (div_pos (by positivity) (volume_pos _))

theorem occupied (hg : Ground t K (2*K) L ψ) : ∃ σ, ψ σ ≠ 0 := by
  by_contra! hz
  have hu := hg.1
  simp [mass,hz] at hu

theorem has_count (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) : ∃ m, HasCount m ψ := by
  obtain ⟨σ,hs⟩ := occupied hg
  refine ⟨countBits σ,fun τ hτ => ?_⟩
  exact_mod_cast (at_half hl ht hk hg hτ).trans (at_half hl ht hk hg hs).symm

theorem proportional (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (hf : Ground t K (2*K) L φ) :
    ∃ a : ℂ, φ = a • ψ ∧ conj a * a = 1 := by
  obtain ⟨σ,hs⟩ := occupied hg
  have hw : AtEnergy t K (2*K) (energy t K (2*K) L ψ) L φ :=
    (hg.iff_eigen _).mp (by rw [hf.1,mul_one]; exact (hf.2 _ hg.1).antisymm (hg.2 _ hf.1))
  have he := hw.combo hg.eigen (ψ σ) (φ σ)
  let a := φ σ / ψ σ
  have hv : φ = a • ψ := by
    funext τ
    by_cases hb : (countBits τ:ℝ) = volume L/2
    · have hh : countBits σ = countBits τ := by
        exact_mod_cast (at_half hl ht hk hg hs).trans hb.symm
      obtain ⟨e,he'⟩ := Switch.match_config hh
      have hp : e ∈ preserveZero _ := swaps_generate _ (hg.zero_hop ht he) _
      have hj := hp σ (by simp [mul_comm])
      rw [he'] at hj
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at hj
      simp only [a,Pi.smul_apply,smul_eq_mul]
      field_simp
      linear_combination hj
    · have hy : φ τ = 0 := by_contra fun h => hb (at_half hl ht hk hf h)
      have hz : ψ τ = 0 := by_contra fun h => hb (at_half hl ht hk hg h)
      simp [hy,hz]
  refine ⟨a,hv,?_⟩
  have hu := hf.1
  rw [hv,mass_smul,hg.1,mul_one] at hu
  rw [Complex.conj_mul',← Complex.ofReal_pow,hu,Complex.ofReal_one]

theorem unique (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (hf : Ground t K (2*K) L φ) (A) : ev φ A = ev ψ A := by
  obtain ⟨a,rfl,ha⟩ := proportional hl ht hk hg hf
  rw [← br_ev,mulVec_smul,smul_br,br_smul,← mul_assoc,ha,one_mul,br_ev]

end XY.Square.Poles
