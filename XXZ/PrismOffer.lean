module

public import XXZ.PrismEven

/-!
# Including a rational corner square in the spatial bill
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

def oddR (T : Chart) (k n : ℕ) (c : ℤ) :=
  Spins.collect (fun z => cash n z (65536*Spins.price T k z - c*alt z)) (cells n)

theorem odd_ok (h : symmetric M) (T : Chart) (k n c) :
    Means (slotVal M) (oddR T k n c)
      (65536*oddSum T M k n - (c:ℝ)*Bands.expand M n 1 1) := by
  have he : 65536*oddSum T M k n - (c:ℝ)*Bands.expand M n 1 1 =
      Dots.total (cells n) (fun z => ((65536*Spins.price T k z - c*alt z:ℤ):ℝ)*M n z) := by
    rw [cell_sum,oddSum,Bands.expand,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by rw [corner_alt]; push_cast; ring
  rw [he]
  exact sum_ok _ _ _ (fun _ _ => cash_value h _ _ _)

def offer (C T : Chart) (r s : ℤ) : Report :=
  sumR (mulR 65536 (totalEven C))
    (sumR (sumR (oddR T 1 1 (r*r)) (oddR T 2 3 (2*r*s))) (oddR T 3 5 (s*s)))

def fraction (r : ℤ) := (r:ℝ)/2^40
def net (C T : Chart) (r s : ℤ) (M : Moments) :=
  margin C T M - corner M (fraction r) (fraction s)

theorem offer_ok (h : symmetric M) (C T : Chart) (r s : ℤ) :
    Means (slotVal M) (offer C T r s) (2^80 * net C T r s M) := by
  have ha := ((even_total h C).mul 65536).add
    (((odd_ok h T 1 1 (r*r)).add (odd_ok h T 2 3 (2*r*s))).add (odd_ok h T 3 5 (s*s)))
  unfold net margin corner fraction oddPart
  have hu : (unitPrice:ℝ) = 2^64 := by norm_num [unitPrice]
  rw [hu]
  convert ha using 1 <;> try rfl
  push_cast
  ring

end XY.Square.Dots.Prism
