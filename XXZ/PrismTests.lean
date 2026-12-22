module

public import XXZ.PrismProgram
public import XXZ.SpinData.PriceSinglet
public import XXZ.SpinData.PriceA1002
public import XXZ.SpinData.PriceA1010
public import XXZ.SpinData.PriceA1020
public import XXZ.SpinData.PriceA1040
public import XXZ.SpinData.PriceA1070
public import XXZ.SpinData.PriceA1100
public import XXZ.SpinData.PriceA1190

/-!
# The eight accepted spectral inequalities on the same boxes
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

def plan1000 : Test :=
  ⟨Singlet.coefficients, Singlet.terms, Singlet.result, 0, 0, 1000, tariffSinglet⟩

theorem accepted1000 : plan1000.Accepted library := by
  refine ⟨quiet _ _ _, Singlet.backs, Singlet.normalization,
    Singlet.bound, ?_, paySinglet⟩
  norm_num [plan1000,mix]

def plan1002 : Test :=
  ⟨A1002.coefficients, A1002.terms, A1002.result, 17567412558, -480204531, 1023, tariffA1002⟩

theorem accepted1002 : plan1002.Accepted library := by
  refine ⟨quiet _ _ _, A1002.backs, A1002.normalization,
    A1002.bound, ?_, payA1002⟩
  norm_num [plan1002,mix]

def plan1010 : Test :=
  ⟨A1010.coefficients, A1010.terms, A1010.result, 19345874231, -454865571, 1140, tariffA1010⟩

theorem accepted1010 : plan1010.Accepted library := by
  refine ⟨quiet _ _ _, A1010.backs, A1010.normalization,
    A1010.bound, ?_, payA1010⟩
  norm_num [plan1010,mix]

def plan1020 : Test :=
  ⟨A1020.coefficients, A1020.terms, A1020.result, 20575700874, -436407130, 1230, tariffA1020⟩

theorem accepted1020 : plan1020.Accepted library := by
  refine ⟨quiet _ _ _, A1020.backs, A1020.normalization,
    A1020.bound, ?_, payA1020⟩
  norm_num [plan1020,mix]

def plan1040 : Test :=
  ⟨A1040.coefficients, A1040.terms, A1040.result, 18457916145, -419279355, 1470, tariffA1040⟩

theorem accepted1040 : plan1040.Accepted library := by
  refine ⟨quiet _ _ _, A1040.backs, A1040.normalization,
    A1040.bound, ?_, payA1040⟩
  norm_num [plan1040,mix]

def plan1070 : Test :=
  ⟨A1070.coefficients, A1070.terms, A1070.result, 16439802896, -354346347, 1860, tariffA1070⟩

theorem accepted1070 : plan1070.Accepted library := by
  refine ⟨quiet _ _ _, A1070.backs, A1070.normalization,
    A1070.bound, ?_, payA1070⟩
  norm_num [plan1070,mix]

def plan1100 : Test :=
  ⟨A1100.coefficients, A1100.terms, A1100.result, 15848300356, -283231941, 2310, tariffA1100⟩

theorem accepted1100 : plan1100.Accepted library := by
  refine ⟨quiet _ _ _, A1100.backs, A1100.normalization,
    A1100.bound, ?_, payA1100⟩
  norm_num [plan1100,mix]

def plan1200 : Test :=
  ⟨A1190.coefficients, A1190.terms, A1190.result, 0, 0, 3000, tariffA1190⟩

theorem accepted1200 : plan1200.Accepted library := by
  refine ⟨quiet _ _ _, A1190.backs, A1190.normalization,
    A1190.bound, ?_, payA1190⟩
  norm_num [plan1200,mix]

end XY.Square.Dots.Prism
