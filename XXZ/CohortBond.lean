module

public import XXZ.CohortInvoice
public import XXZ.PrismReceipt

/-!
# Spatial estimates before expanding the common spin matchings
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

open Atlas

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {m : ℕ} {p : List Equation} {u v : Pages} {s : Slice}

def heldValue (D : Index) (m : ℕ) (s : Slice) (w : World) :=
  ∑ k ∈ range m, subtotal D s w k (Atlas.span s k)

theorem subtotal_ok (D m s) : Gives D m (Atlas.spread s) (heldValue D m s) :=
  Eventually.of_forall fun w => ⟨_,fun k _ => wideLine_ok D s w k (Atlas.span s k),rfl⟩

def market (u v : Pages) (s : Slice) (c e : ℤ) (r : ℕ → ℤ) :=
  Atlas.join (Atlas.join (Atlas.join (Atlas.join (Atlas.times 2304 u) (Atlas.times (-27) v))
    (Atlas.spread s)) (front c e)) (Atlas.bill r)

def marketScale : ℤ := 27*2^95

def Promised (D : Index) (m : ℕ) (A : Test) (s : Slice) (p : List Equation) (c e : ℤ) :=
  ∀ᶠ w in large, (c:ℝ) + 4*e*target w + 27*(1-ratio w)*correction p w - heldValue D m s w ≤
    (marketScale:ℝ)*A.invariant w

theorem statement {c e : ℤ} {r f} {A : Test}
    (hn : 0 < m) (h0 : D 0 = 0) (h1 : unpack (D 1) = [(0,step true)])
    (ha : Gives D m u (fun w => 384 * 2^80 * A.invariant w)) (hb : Liable D m v p)
    (hr : Verified (rates D r f) 0 m) (hc : Verified (closed ∘ market u v s c e r) 0 m) :
    Promised D m A s p (c - (sumNat f m:ℤ)) e := by
  filter_upwards [ha,hb,subtotal_ok D m s] with w hw h' hs
  obtain ⟨y,hy,hy'⟩ := h'
  obtain ⟨z,hz,hz'⟩ := bill_ok hr w
  have hu := (((((hw.mul 2304).add (hy.mul (-27))).add hs).add (front_ok c e hn h0 h1 w)).add hz).done hc
  unfold marketScale
  push_cast at hu ⊢
  linarith only [hu,hy',hz']

theorem Liable.with_profit (ha : Profits D m u) (hb : Liable D m v p) :
    Liable D m (Atlas.join u v) p := by
  simpa using (no_cost ha).add hb

end XY.Square.Dots.Prism
