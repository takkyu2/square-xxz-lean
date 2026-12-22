module

public import XXZ.AtlasDebit
public import XXZ.Measures.Price
public import XXZ.StripSecant

/-!
# Thermodynamic and spectral allowances at the isotropic point
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Bands Bands.Ledger Bands.Spins Bands.Factor

variable {t K μ : ℝ} {ω : State}

theorem floor_pressure : ∀ᶠ w in large, w.Iso → w.t = 1/2 → 0.33438926 ≤ target w := by
  let r : ℝ := 1/2
  have ht : 0 < r := by norm_num [r]
  have he := SquareBand.Input.Plane.line ht.le (show 0 ≤ 2*r by positivity)
  have hp : r*(1+4*0.33438926) < pressure r (2*r) (2*(2*r)) := by
    unfold r at *
    linarith only [he]
  have h := (box_pressure_limit r (2*r) (2*(2*r))).eventually (lt_mem_nhds hp)
  filter_upwards [(show Tendsto World.L large atTop from tendsto_comap).eventually h] with w hw hi hw'
  have hb := box w hi
  change w.t = r at hw'
  rw [hw'] at hb
  rw [hb] at hw
  have hc := lt_of_mul_lt_mul_left hw ht.le
  linarith only [hc]

theorem singlet_strength : strength (program Ledger.Singlet.terms) ≤ 1 := by
  rw [strength_eq,div_le_iff₀ unit_pos,one_mul]
  exact_mod_cast (by decide +kernel : origin Ledger.Singlet.terms ≤ (unitPrice:ℤ))

theorem max_fee {v : Ledger.Note} (h : (1000000:ℤ)*(v.2+30000000*common) ≤
    20711*(unitPrice:ℤ)*common) : totalFee v ≤ 0.020731 := by
  have h' : (1000000:ℝ)*((v.2:ℝ)+30000000*common) ≤ 20711*(unitPrice:ℝ)*common := by
    exact_mod_cast h
  have hc : (0:ℝ) < common := by exact_mod_cast common_pos
  unfold totalFee
  rw [← le_sub_iff_add_le,div_le_iff₀ unit_pos,← le_sub_iff_add_le,div_le_iff₀ hc]
  linarith only [h']

theorem singlet_fee : totalFee Ledger.Singlet.result ≤ 0.020731 :=
  max_fee (by decide +kernel)

def Invoice : Prop :=
  ∀ᶠ w in large, w.Iso → (-108361959538876853329575542784:ℝ) +
    4*83103305103326772237642498048*target w - 6102002269771995455422464 ≤
    16777216 * ((Spins.scale:ℝ) * margin Ledger.Singlet.terms
      (Ledger.unroll Ledger.Singlet.result.1) (profile w))

theorem Invoice.meets (h : Invoice) : Reaches Ledger.Singlet.terms Ledger.Singlet.result (27/10000) := by
  intro ε hε
  filter_upwards [h,floor_pressure] with w hw hp hi ht
  specialize hw hi
  rw [show (Spins.scale:ℝ) = 7083549724304467820544 by norm_num [Spins.scale,unitPrice]] at hw
  linarith only [hw,hp hi ht,singlet_strength,singlet_fee,hε]

theorem Invoice.detects (h : Invoice) : Detected (1/2) 1 (1/3) (27/10000) :=
  Reaches.detect Ledger.Singlet.backs Ledger.Singlet.normalization Ledger.Singlet.bound h.meets

theorem Invoice.neel (h : Invoice) (ht : 0 < t) : 81/10000 ≤ M t (2*t) (4*t)^2/4 := by
  obtain ⟨ω,hw⟩ := ti_exists t (2*t) (2*(2*t))
  have hd : Detected (1/2) ((2*t)/(2*t)) (1/3) (27/10000) := by
    rw [div_self (by positivity : 2*t ≠ 0)]
    exact h.detects
  have hb := Detected.physical ht (by positivity) hd (by norm_num) hw
  simp only [le_refl,ite_true,EasyAxis.intensity,Corner.law ht hw] at hb
  rw [show 4*t = 2*(2*t) by ring]
  linarith only [hb]

end XY.Square.Dots.Atlas
