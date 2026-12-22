module

public import XXZ.ColorDebit
public import XXZ.PrismAllowance
public import XXZ.PrismTests

/-!
# Encoding the central singlet inequality with the same normalization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Bands.Ledger

def coreValue : ℤ := -9*(108361959538876853329575542784+6102002269771995455422464)
def coreSlope : ℤ := 9*83103305103326772237642498048

theorem singlet_payment (h : SingletBound) :
    ∀ᶠ w in large, (coreValue:ℝ) + 4*coreSlope*target w +
      27*(1-ratio w)*correction probes w - 0 ≤ (marketScale:ℝ)*plan1000.invariant w := by
  filter_upwards [h] with w hw
  have ht : plan1000.invariant w = margin costTest (Ledger.unroll bill.1) (profile w) := by
    rw [Test.invariant,net]
    change _ - corner _ (fraction 0) (fraction 0) = _
    rw [show fraction 0 = 0 by norm_num [fraction],show corner (profile w) 0 0 = 0 by simp [corner],
      sub_zero]
    rfl
  rw [ht]
  norm_num [coreValue,coreSlope,marketScale,Spins.scale,Factor.unitPrice] at hw ⊢
  linarith only [hw]

theorem singlet_credit {b : Handbook} {g : Index} (h : SingletBound)
    (hx : first D n) (hb : CheckedRows D b zNumber) (hg : (zGroup b g probes 0).ok) :
    Owed D plan1000 coreValue coreSlope (zFee b g probes 0)
      (postTerms n coreSlope (zGroup b g probes 0).items []) :=
  posted (f:=fun _ => 0) (singlet_payment h) hx (Eventually.of_forall fun _ _ => rfl)
    (zGroup_ok hb g probes 0 hg)

theorem no_discount (D q) : Allowance D q [] :=
  Eventually.of_forall fun _ _ => le_rfl

end XY.Square.Dots.Prism
