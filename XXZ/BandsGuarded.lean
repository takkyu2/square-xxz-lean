module

public import XXZ.BandsOutward

/-!
# Comparison of seven signed products without carry into adjacent entries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

set_option exponentiation.threshold 512

def guarded (x y : ℤ) := ( (2:ℤ)^350 * spaced 352 207 + y*x).toNat

theorem guarded_digit {C : Chart} (hc : Limited C) {X Y : Data} (hx : Small X) (hy : Small Y)
    {x y : ℤ} (ex : x = Strip.Lanes.form 352 182 (interleave C X)) (ey : y = reverseWord Y)
    (hk : k < 7) :
    (raw 352 (guarded x y) (26*k+25):ℤ) = (2:ℤ)^350 + product C X Y k := by
  let f := output (interleave C X) Y
  have hh : ∀ j < 207, 0 ≤ (2:ℤ)^350 + f j ∧ (2:ℤ)^350 + f j < 2^352 := by
    intro j _
    have hb : |f j| ≤ 2^344 := output_bound hc hx hy j
    rw [abs_le] at hb
    omega
  rw [raw_eq,guarded,ex,ey,← output_eq,← form_const (by decide : 0 < 352),
    ← form_add,Strip.Lanes.read hh (by omega : 26*k+25 < 207)]
  exact congrArg ((2:ℤ)^350 + ·) (center_val _ _ _ hk)

def accepts (E : ℕ → ℕ) (z : ℕ) (x y : ℤ) (k : ℕ) : Bool :=
  Nat.ble (raw 352 (guarded x y) (26*k+25)+(E k+2^87)*panelDen)
    ((raw 88 z (4+k))*panelDen + 2^350)

theorem accepts_sound {C : Chart} (hc : Limited C) {X Y : Data} (hx : Small X) (hy : Small Y)
    {x y : ℤ} (ex : x = Strip.Lanes.form 352 182 (interleave C X)) (ey : y = reverseWord Y)
    {z : ℕ} {E : ℕ → ℕ} (hk : k < 7) (ha : accepts E z x y k) :
    product C X Y k ≤ (data z (4+k) - E k) * panelDen := by
  have hd : data z (4+k) = (raw 88 z (4+k):ℤ)-2^87 := by
    simp only [data,scalar,raw_eq,ite_eq_right (show 4+k ≠ 0 by omega),Nat.cast_pow,Nat.cast_ofNat]
  have hb : (raw 352 (guarded x y) (26*k+25):ℤ)+((E k:ℤ)+2^87)*panelDen ≤
      (raw 88 z (4+k):ℤ)*panelDen + 2^350 := by
    exact_mod_cast Nat.ble_eq.mp ha
  rw [guarded_digit hc hx hy ex ey hk] at hb
  rw [hd]
  linarith only [hb]

end XY.Square.Bands.Ledger
