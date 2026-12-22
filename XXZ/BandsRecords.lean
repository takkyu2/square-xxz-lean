module

public import XXZ.BandsColumns

/-!
# Checking the rational Fourier bounds at all twenty-five pins
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def countNat (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

theorem countNat_eq (n : ℕ) (f : ℕ → ℕ) : countNat n f = ∑ j ∈ range n, f j := by
  unfold countNat
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

def fundTest (C : Chart) (n : ℕ) (E : Rows) :=
  (List.range 7).all fun k => Nat.ble
    (countNat 26 fun i => countNat 26 fun j => (C k i j).natAbs * errNum n i j)
    (E k*errDen n)

theorem funded_of_test {C : Chart} {E : Rows} (h : fundTest C n E) : Funded C n E := by
  simpa only [fundTest,countNat_eq,List.all_eq_true,List.mem_range,Nat.ble_eq,Funded,burden] using h

def tap (i : ℕ) : Tap := ⟨i%5,by omega⟩
theorem tap_val (p : Tap) : tap p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)

def audit (E : Rows) (z t : ℕ) (w e : Data) : Bool :=
  (List.range 5).all fun i => (List.range 5).all fun j =>
    (List.range 7).all (accepts E (raw 2504 z (25*t+(i*5+j))) (w i) (e j))

def WestExact (A : Rows) (n I : ℕ) (w : Data) :=
  ∀ p : Tap, w p.val = west A (ctrlInt n I p)
def EastExact (n J : ℕ) (e : Data) :=
  ∀ p : Tap, e p.val = east (ctrlInt n J p)

theorem respects_of_audit {C : Chart} {A E : Rows} {w e : Data} {z t : ℕ}
    (hp : Paired C A) (hi : Within n I) (hj : Within n J)
    (hw : WestExact A n I w) (he : EastExact n J e) (ha : audit E z t w e) :
    Respects C n I J E z t := by
  intro p k hk
  dsimp only [audit] at ha
  simp only [List.all_eq_true,List.mem_range,raw_eq] at ha
  exact accepts_sound hp.limited (small_ctrl hi p.1) (small_ctrl hj p.2)
    ((hw p.1).trans (west_eq hp _)) ((he p.2).trans (east_eq _)) hk
    (ha _ p.1.isLt _ p.2.isLt k hk)

def viewWest (A : Rows) (n I p : ℕ) := west A (ctrlInt n I (tap p))
def viewEast (n J p : ℕ) := east (ctrlInt n J (tap p))

theorem west_exact (A : Rows) (n I : ℕ) : WestExact A n I (viewWest A n I) :=
  fun p => by rw [viewWest,tap_val]
theorem east_exact (n J : ℕ) : EastExact n J (viewEast n J) :=
  fun p => by rw [viewEast,tap_val]

end XY.Square.Bands.Ledger
