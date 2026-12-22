module

public import XXZ.PrismParity

/-!
# Exact Pauli multiplication in two binary strings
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

theorem tooth_mul (w p n a x y) :
    tooth w p n a x * tooth w p n a y = tooth w p n a (x ^^ y) := by
  cases x <;> cases y <;> simp [tooth,ink,Dots.sq]

theorem ribbon_mul (hp : Function.Injective p) (n : ℕ) (a : Dye) (x y : ℕ) :
    ∀ᶠ w in large, ribbon w p n a x * ribbon w p n a y = ribbon w p n a (x ^^^ y) := by
  induction n with
  | zero => simp [ribbon,slots,run,place]
  | succ n ih =>
    filter_upwards [ih,miss hp n a a x (y.testBit n)] with w hw hn
    rw [ribbon_next,ribbon_next,ribbon_next,Nat.testBit_xor,← Matrix.mul_assoc,
      Matrix.mul_assoc (tooth w p n _ _),← hn.eq,← Matrix.mul_assoc,tooth_mul,Matrix.mul_assoc,hw]

theorem tooth_ZX (w p n x y) :
    tooth w p n .z x * tooth w p n .x y =
    sgn (x && y) • (tooth w p n .x y * tooth w p n .z x) := by
  cases x <;> cases y <;> simp [tooth,ink,sgn]
  rw [Dots.times _ .z .x (by decide),Dots.times _ .x .z (by decide)]
  simp [Dots.direct,Dots.third]

theorem ribbon_ZX (hp : Function.Injective p) (n x y : ℕ) :
    ∀ᶠ w in large, ribbon w p n .z x * ribbon w p n .x y =
      char n (x &&& y) • (ribbon w p n .x y * ribbon w p n .z x) := by
  induction n with
  | zero => simp [char,ribbon,slots,run,place]
  | succ n ih =>
    filter_upwards [ih,miss hp n .x .z x (y.testBit n),miss hp n .z .x y (x.testBit n)]
      with w hw ha hb
    rw [ribbon_next,ribbon_next,char_next,Nat.testBit_and,
      ← Matrix.mul_assoc,Matrix.mul_assoc (tooth w p n _ _),← ha.eq,← Matrix.mul_assoc,
      tooth_ZX,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,hw,Matrix.mul_smul,
      smul_comm,smul_smul,Matrix.mul_assoc (tooth w p n .x _),
      ← Matrix.mul_assoc (tooth w p n .z _),hb.eq]
    simp only [Matrix.mul_assoc]

abbrev Mask := ℕ × ℕ

def product (u v : Mask) : Mask := (Nat.xor u.1 v.1,Nat.xor u.2 v.2)
def twistSign (u v : Mask) := sign (Nat.land u.2 v.1)

def string (w p) (u : Mask) :=
  ribbon w p 1024 .x u.1 * ribbon w p 1024 .z u.2

theorem product_eq (hp : Function.Injective p) (u v : Mask) :
    ∀ᶠ w in large, string w p u * string w p v =
      (twistSign u v:ℂ) • string w p (product u v) := by
  filter_upwards [ribbon_mul hp 1024 .x u.1 v.1,ribbon_mul hp 1024 .z u.2 v.2,
    ribbon_ZX hp 1024 u.2 v.1] with w ha hb hc
  rw [string,string,← Matrix.mul_assoc,Matrix.mul_assoc (ribbon w p 1024 .x u.1),hc,
    Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,ha,Matrix.mul_assoc,hb,
    twistSign,sign_eq]
  rfl

end XY.Square.Dots.Prism
