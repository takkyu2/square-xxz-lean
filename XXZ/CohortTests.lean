module

public import XXZ.CohortInvoice
public import XXZ.PrismTests
public import XXZ.SpinData.PriceAxis9500

/-!
# Spectral tests on the easy-plane side of the near-isotropic interval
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

def plan950 : Test :=
  ⟨Axis9500.coefficients, Axis9500.terms, Axis9500.result, 30559065086, -161108044,
    735, tariffAxis9500⟩

def plan997 : Test := {plan950 with z := 966}

theorem accepted950 : plan950.Accepted library := by
  refine ⟨quiet _ _ _, Axis9500.backs, Axis9500.normalization,
    Axis9500.bound, ?_, payAxis9500⟩
  norm_num [plan950,mix]

theorem accepted997 : plan997.Accepted library := by
  refine ⟨quiet _ _ _, Axis9500.backs, Axis9500.normalization,
    Axis9500.bound, ?_, payAxis9500⟩
  norm_num [plan997,mix]

end XY.Square.Dots.Prism
