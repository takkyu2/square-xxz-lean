module

public import XXZ.PrismReal

/-!
# Three bond masks and the local XXZ operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

def pairBit (i j : ℕ) (a : Dye) :=
  product (singleBit i a) (singleBit j a)

def linkSign : Dye → ℤ
  | .y => -1
  | _ => 1

theorem tweak_zero (x y : Mask) (h : x.2 &&& y.1 = 0) : (twistSign x y:ℂ) = 1 := by
  rw [twistSign,sign_eq,show Nat.land x.2 y.1 = 0 from h]
  simp [char,sgn]

theorem separate_bits {i j : ℕ} (h : i ≠ j) :
    Nat.shiftLeft 1 i &&& Nat.shiftLeft 1 j = 0 := by
  change (1:ℕ) <<< i &&& ((1:ℕ) <<< j) = 0
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hi : i = k
  · subst k
    simp [Nat.testBit_and,h.symm]
  simp [Nat.testBit_and,hi]

theorem pair_bit (hp : Function.Injective p) {i j : ℕ} (hi : i < 1024) (hj : j < 1024)
    (hne : i ≠ j) (a : Dye) :
    ∀ᶠ w in large, ink w (p i) a * ink w (p j) a =
      (linkSign a:ℂ) • string w p (pairBit i j a) := by
  filter_upwards [product_eq hp (singleBit i a) (singleBit j a)] with w hw
  have he : (singleBit i a).2 &&& (singleBit j a).1 = 0 := by
    cases a <;> simp only [singleBit,Nat.zero_and,Nat.and_zero,separate_bits hne]
  rw [single_bit _ _ _ hi,single_bit _ _ _ hj,Matrix.smul_mul,Matrix.mul_smul,hw,
    tweak_zero _ _ he,one_smul,smul_smul,pairBit]
  cases a <;> simp [offset,linkSign,Complex.I_mul_I]

def level (a : Dye) : ℕ := if a = .z then 1 else 0

def weight (d : ℝ) (a : Dye) := (linkSign a:ℂ) * (d:ℂ) ^ level a

def layer (p : ℕ → Cell) (w : World) (d : ℝ) (i j : ℕ) (a : Dye) :=
  weight d a • string w p (pairBit i j a)

theorem aniso_eq (hp : Function.Injective p) {i j : ℕ} (hi : i < 1024)
    (hj : j < 1024) (hne : i ≠ j) :
    ∀ᶠ w in large, ∀ d, aniso d (point w (p i)) (point w (p j)) =
      layer p w d i j .x + layer p w d i j .y + layer p w d i j .z := by
  filter_upwards [pair_bit hp hi hj hne .x,pair_bit hp hi hj hne .y,pair_bit hp hi hj hne .z]
    with w hx hy hz d
  unfold ink at *
  rw [aniso,Dots.pair,zz,hx,hy,hz]
  simp [layer,weight,level,linkSign]
  module

theorem product_comm (u v : Mask) : product u v = product v u := by
  change (u.1 ^^^ v.1,u.2 ^^^ v.2) = (v.1 ^^^ u.1,v.2 ^^^ u.2)
  rw [Nat.xor_comm u.1,Nat.xor_comm u.2]

def parity (u v : Mask) := Int.sub (twistSign u v) (twistSign v u)

theorem commutator (hp : Function.Injective p) (u v : Mask) :
    ∀ᶠ w in large, adOp (string w p u) (string w p v) =
      (parity u v:ℂ) • string w p (product u v) := by
  filter_upwards [product_eq hp u v,product_eq hp v u] with w h h'
  rw [adOp,h,h',product_comm v,← sub_smul,parity]
  exact congrArg (fun z : ℂ => z • string w p (product u v))
    (Int.cast_sub (R:=ℂ) _ _).symm

end XY.Square.Dots.Prism
