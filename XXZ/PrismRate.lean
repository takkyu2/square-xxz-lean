module

public import XXZ.PrismRange
public import XXZ.SpinData.PriceSinglet

/-!
# The checked change of the singlet functional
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

open Polys

set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option Elab.async false

theorem slope_certificate :
    1005 * (changeCost tariffSinglet library:ℤ) ≤ 3800 * scaleNet := by
  decide +kernel

theorem inside_band (hs : SingletBound) (ht : 0 < t) (hv : |delta t K-1| ≤ 1/4200)
    {ω : State} (hw : Minimizes t K (2*K) ω) :
    (if K ≤ 2*t then (2:ℝ)*(1/2000) else 0) + (if 2*t ≤ K then 1/2000 else 0) ≤
      condensate ω + bz ω :=
  interval catalog paySinglet slope_certificate hs ht hv hw

end XY.Square.Dots.Prism
