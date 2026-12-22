module

public import XXZ.BandsSeries
public import XXZ.DotsReport

/-!
# Checked addition of arbitrary signed Fourier coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Rays

open Finset Factor Ledger Dots

variable {L n m i j u v : ℕ} {t K a b : ℝ} {ψ : Wave (Site L)} {F : Harmonics} {k : Slot}

def gather (f : ℕ → Report) : ℕ → Report
  | 0 => blank
  | n+1 => sumR (gather f n) (f n)

theorem means_gather {q : ℕ → ℝ} {f : ℕ → Report} {g : ℕ → ℝ}
    (h : ∀ i < n, Means q (f i) (g i)) : Means q (gather f n) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ n ih =>
    rw [gather,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

def item (x y : ℕ) := x*26+y

def readH (F : Harmonics) (r : ℕ) := F ((r/26:ℕ),(r%26:ℕ))

theorem read_value (F : Harmonics) (x : ℕ) (hy : j < 26) :
    readH F (item x j) = F (x,j) := by
  rw [readH,item,show (x*26+j)/26=x by omega,show (x*26+j)%26=j by omega]

def address (x y : ℕ) := item (max x y) (min x y)

theorem read_abs (hf : SquareSym F) (i j : ℤ) (hi : i.natAbs < 26) :
    readH F (address i.natAbs j.natAbs) = F (i,j) := by
  rw [address,read_value _ _ ((min_le_left ..).trans_lt hi)]
  simpa only [rep,Nat.cast_max,Nat.cast_min,Int.natCast_natAbs] using hf.at_rep (i,j)

def invoiceRow (C : Chart) (k : ℕ) :=
  gather (fun i => gather (fun j => monomial (item i j) (C k i j)) 26) 26

theorem means_invoice (C : Chart) (k : Slot) (F : Harmonics) :
    Means (readH F) (invoiceRow C k) (unitPrice * program C k F) := by
  change Means _ _ ((unitPrice:ℝ) * ((∑ i ∈ range 26, ∑ j ∈ range 26,
    (C k i j:ℝ) * F (i,j)) / unitPrice))
  rw [mul_div_cancel₀ _ unit_pos.ne']
  apply means_gather
  intro i _
  apply means_gather
  intro j hj
  rw [← read_value F i hj]
  exact means_mono _ _

end XY.Square.Bands.Rays
