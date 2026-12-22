module

public import XXZ.PrismStability
public import XXZ.PrismProbes

/-!
# Fixed-centre spatial bound on both sides of isotropy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Ledger Bands.Spins Bands.Factor

variable {D : Index} {C T : Chart} {M : Moments} {a b : ℝ} {r s : ℤ} {v : Cell}

open Atlas.Singlet

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev costTest := Ledger.Singlet.terms
abbrev bill := Ledger.Singlet.result

def SingletBound :=
  ∀ᶠ w in large, (-108361959538876853329575542784:ℝ) +
    4*83103305103326772237642498048*target w - 6102002269771995455422464 +
    3*(1-ratio w)*correction probes w ≤
      16777216 * ((Spins.scale:ℝ) * margin costTest (Ledger.unroll bill.1) (profile w))

theorem account (hb : Verified (closed ∘ signed) 0 pageCount) : SingletBound := by
  have h := receipt (n:=pageCount) (t:=16777216) (c:=constantTerm) (e:=Atlas.Singlet.energy)
    (by decide +kernel) empty_code first_code margin_ok valid_sum all_costs hb
  rw [total_cost] at h
  simp only [Atlas.Singlet.energy,constantTerm,Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] at h
  exact h

theorem marginal (hs : SingletBound) (hk : 0 < K) :
    ∀ᶠ w in large, w.t=1/2 → w.K=K →
      0.023454 - 5.24 * |K-1| ≤ margin costTest (Ledger.unroll bill.1) (profile w) := by
  filter_upwards [hs,anchor hk] with w he hf ht hw
  have hb := deduct probes w
  rw [charge_sum] at hb
  rw [show ratio w = K by rw [ratio,ht,hw]; ring] at hb he
  rw [show (Spins.scale:ℝ) = 7083549724304467820544 by norm_num [Spins.scale,unitPrice]] at he
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [he,hb,hf ht hw,abs_nonneg (K-1)]

theorem allowance {K : ℝ} (h : |K-1| ≤ 1/4200) :
    chargeAt bill (1-1/3+(1/3)/K) ≤ 0.020734 := by
  have hh : 1-1/3+(1/3)/K ≤ (1.0001:ℝ) := by
    have he : 0.99975 ≤ K := by linarith only [neg_le_abs (K-1),h]
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < K)]
    linarith
  have h1 : 0 ≤ (bill.2:ℝ)/Spins.common :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0:ℤ) ≤ bill.2))
      (by exact_mod_cast common_pos.le)
  have h2 := mul_le_mul_of_nonneg_left hh h1
  have h3 : totalFee bill ≤ 0.020731 := Atlas.singlet_fee
  rw [chargeAt,← le_sub_iff_add_le,div_le_iff₀ unit_pos]
  rw [totalFee,← le_sub_iff_add_le,div_le_iff₀ unit_pos] at h3
  linarith only [h2,h3,unit_pos]

end XY.Square.Dots.Prism
