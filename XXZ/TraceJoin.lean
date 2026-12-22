module

public import XXZ.TraceRound

/-!
# One exact integer functional and the remaining scalar allowance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum
open Ledger Factor

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Dots.Index} {l : List Term} {C T : Chart} {M : Moments}

def totalFee (v : Ledger.Note) :=
  ((v.2:ℝ) / common + 30000000) / unitPrice + 1/50000

def margin (C T : Chart) (M : Moments) :=
  (evenPart C M + oddPart T M) / unitPrice

theorem margin_le (v : Ledger.Note) (h : Eligible M) (C : Chart) :
    margin C (unroll v.1) M - totalFee v ≤
      evenPart C M / unitPrice - finalBill v M 1 := by
  have hh := difference (unroll v.1) h
  have h1 : (v.2:ℝ) / common = ((v.2:ℝ) / tableDen) / squareFee := by
    rw [fee_eq,div_div,mul_comm]
  have h2 : finalBill v M 1 =
      (oddTerms (unroll v.1) M / squareFee + (v.2:ℝ)/common) / unitPrice + 1/50000 := by
    rw [finalBill,h1,Ledger.value,squareFee]
    ring
  rw [h2,margin,totalFee,add_div,add_div,add_div]
  have hv := div_le_div_of_nonneg_right hh unit_pos.le
  rw [add_div] at hv
  linarith only [hv]

def aggregate (l : List Term) (C T : Chart) :=
  sumR (sumR (sumR (evReport l C 0) (evReport l C 1)) (evReport l C 2))
    (sumR (sumR (oddReport l T 1 1) (oddReport l T 2 3)) (oddReport l T 3 5))

def scale : ℤ := 384 * unitPrice

theorem scale_pos : (0:ℝ) < scale := by
  unfold scale
  push_cast
  have := unit_pos
  positivity

theorem Covers.report (h : Covers D l) (C T : Chart) :
    Comes D (aggregate l C T) (fun w => (scale:ℝ) * margin C T (profile w)) := by
  have he := ((h.even C 0 (by decide)).add (h.even C 1 (by decide))).add (h.even C 2 le_rfl)
  have ho := ((h.odd T 1 1 (by decide)).add (h.odd T 2 3 (by decide))).add (h.odd T 3 5 le_rfl)
  filter_upwards [he.add ho] with w hw
  rw [scale,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,margin,mul_assoc,
    mul_div_cancel₀ _ unit_pos.ne',evenPart,oddPart]
  simp only [mul_add]
  exact hw

def Reaches (C : Chart) (v : Ledger.Note) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w in large, w.Iso → w.t = 1/2 →
    b * strength (program C) - ε + totalFee v ≤ margin C (unroll v.1) (profile w)

end XY.Square.Bands.Spins
