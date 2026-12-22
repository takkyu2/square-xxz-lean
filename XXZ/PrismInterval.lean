module

public import XXZ.PrismRate
public import XXZ.AtlasCorner

/-!
# Condensate and checkerboard intensities on an explicit interval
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

theorem band (hs : SingletBound) :
    ∀ t K : ℝ, 0 < t → |delta t K - 1| ≤ 1/4200 →
    ∀ ω, Minimizes t K (2*K) ω → (K < 2*t → 1/1000 ≤ condensate ω) ∧
      (2*t < K → 1/2000 ≤ bz ω) := by
  intro t K ht hv ω hw
  have hk : 0 < K := (div_pos_iff_of_pos_right (show 0 < J t by unfold J; positivity)).mp
    (show 0 < delta t K by linarith only [hv,neg_le_abs (delta t K-1)])
  have he := inside_band hs ht hv hw
  constructor
  · intro h
    rw [ite_eq_left h.le,ite_eq_right (not_le.mpr h),Corner.plane_zero ht hk h hw] at he
    linarith only [he]
  intro h
  rw [ite_eq_right (not_le.mpr h),ite_eq_left h.le,EasyAxis.no_bec ht h hw] at he
  linarith only [he]

end XY.Square.Dots.Prism
