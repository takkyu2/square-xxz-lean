module

public import XXZ.BandsPacket

/-!
# Natural-number evaluation of a whole frequency certificate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

def raw (w z i : ℕ) := (z >>> (w*i)) &&& ((2^w)-1)
theorem raw_eq (w z i : ℕ) : raw w z i = digit w z i :=
  Nat.and_two_pow_sub_one_eq_mod _ _

def debit (i : ℕ) : ℕ := if i=0 then 0 else 2^87

def income (f : ℕ → ℕ) (x : ℕ) :=
  let v := x*x
  let a := 961+10000*v
  let b := 361+625*v
  let c := 961+400*v
  let d := 3249+400*v
  let q := a*b*c*d
  f 0*q + f 1*(v*q) + f 2*(v*v*q) + f 3*(v*v*v*q)

def cost (f : ℕ → ℕ) (x : ℕ) :=
  let v := x*x
  let a := 961+10000*v
  let b := 361+625*v
  let c := 961+400*v
  let d := 3249+400*v
  let q := x*(a*b*c*d)
  f 4*q + f 5*(v*q) + f 6*(v*v*q) + f 7*(v*10000*(b*c*d)) +
    f 8*(v*625*(a*c*d)) + f 9*(v*400*(a*b*d)) + f 10*(v*400*(a*b*c))

def hiSide (f g : ℕ → ℕ) (x y b r : ℕ) :=
  ((income f r + cost g r) <<< 48) + (2*b)*(x+r*y)

def loSide (f g : ℕ → ℕ) (x y b r : ℕ) :=
  ((income g r + cost f r) <<< 48) + (1+r)*b*b + x*x + r*(y*y)

def direct (a b : ℕ) : Bool :=
  let d := a-b
  Nat.ble b a && Nat.beq (d &&& mask 202 208 16) d

def quick (z : ℕ) :=
  let x := enlarge 96 208 8 3 ((z >>> 968) &&& (2^768-1))
  let y := enlarge 96 208 8 3 (z >>> 1736)
  let b := 2^95 * spaced 208 8
  direct (hiSide (raw 88 z) debit x y b (2^208)) (loSide (raw 88 z) debit x y b (2^208))

def batch (n z : ℕ) : Bool := (List.range n).all (fun i => quick (raw 2504 z i))

set_option maxHeartbeats 1500000 in
theorem sides_eq (f g : ℕ → ℕ) (x y b r : ℕ) :
    (hiSide f g x y b r:ℤ) - loSide f g x y b r =
      numer (fun i => (f i:ℤ)-g i) (r:ℤ)*2^48 -
      (((x:ℤ)-b)*((x:ℤ)-b) + (r:ℤ)*(((y:ℤ)-b)*((y:ℤ)-b))) := by
  simp only [hiSide,loSide,income,cost,Nat.shiftLeft_eq_mul_pow,numer]
  push_cast
  ring

theorem direct_sound {a b : ℕ} (h : direct a b) : noBorrow 202 208 16 ((a:ℤ)-b) := by
  simp only [direct,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  have hm : a-b < 1 <<< (208*16) :=
    (h.2 ▸ Nat.and_le_right (n:=a-b) (m:=mask 202 208 16) :
      a-b ≤ mask 202 208 16).trans_lt (by decide +kernel)
  rw [← Nat.cast_sub h.1]
  simp only [noBorrow,Int.toNat_natCast,clip,packedLanes,h.2,Nat.mod_eq_of_lt hm,beq_self_eq_true]

set_option exponentiation.threshold 1024 in
theorem quick_sound {z : ℕ} (h : quick z) : verified z := by
  unfold quick at h
  rw [Nat.and_two_pow_sub_one_eq_mod] at h
  have e := direct_sound h
  rw [sides_eq] at e
  simp only [raw_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  exact e

theorem batch_sound {n z : ℕ} (h : batch n z) : passes n z := by
  apply List.all_eq_true.mpr
  intro i hi
  have e := List.all_eq_true.mp h i hi
  rw [raw_eq] at e
  exact quick_sound e

end XY.Square.Bands.Factor
