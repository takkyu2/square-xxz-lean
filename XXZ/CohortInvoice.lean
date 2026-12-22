module

public import XXZ.PrismProgram

/-!
# Pricing the invariant part of any admitted directional test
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

def invoice (rows : List Spins.Term) (l : List Item) (f : ℕ → ℤ) :=
  Spins.collect (fun x => purchase rows x.n (x.i,x.j) (f x.index * 2^(5-x.n))) l

theorem Test.invoice_ok (A : Test) {rows l R} (h : Library D l) (ha : A.Accepted l)
    (hr : Covers R rows) :
    Comes R (invoice rows l A.tariff) (fun w => 384 * 2^80 * A.invariant w) := by
  have hv (w : World) : 384 * 2^80 * A.invariant w =
      Dots.total l (fun x => 384 * ((A.tariff x.index:ℝ)*profile w x.n (x.i,x.j))) := by
    have hs := sym w 1 (1/3)
    rw [trial] at hs
    rw [Test.invariant,mul_assoc,← h.aligned ha.2.2.2.2.2 hs,values,← total_mul]
  simp only [hv]
  exact Spins.collect_ok (f:=fun w x => 384 * ((A.tariff x.index:ℝ)*profile w x.n (x.i,x.j)))
    l (fun x hx => hr.unit (h x hx).1 (x.i,x.j) (A.tariff x.index))

theorem Test.charged (A : Test) {rows l R m b} (h : Library D l) (ha : A.Accepted l)
    (hr : Covers R rows)
    {E} (he : Atlas.agrees E m b (some R) (invoice rows l A.tariff)) :
    Atlas.Gives E m (Atlas.spread b) (fun w => 384 * 2^80 * A.invariant w) :=
  Atlas.relocate (E:=some R) (A.invoice_ok h ha hr) he

end XY.Square.Dots.Prism
