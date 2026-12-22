module

public import XXZ.PrismMono

/-!
# Commutator of a bond with one monomial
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

def emit (k : ℕ) (c : ℤ) : Spins.Terms := bif c == 0 then [] else [(k,c)]

theorem emit_eq (w p d k c) :
    rowOp w p d (emit k c) = (c:ℂ) • elem w p d k := by
  by_cases hc : c = 0 <;> simp [rowOp,emit,hc,lin]

def raw (i j : ℕ) (a : Dye) (x : ℕ) : Spins.Terms :=
  let b := pairBit i j a
  emit (unitKey (Nat.add (level a) (degree x)) (product b (both x)))
    (Int.mul (linkSign a) (parity b (both x)))

theorem layer_ad (hp : Function.Injective p) {i j : ℕ} (hi : i < 1024)
    (hj : j < 1024) (a x) :
    ∀ᶠ w in large, ∀ d, adOp (layer p w d i j a) (elem w p d x) =
      rowOp w p d (raw i j a x) := by
  have hb : basis (pairBit i j a) := basis_product (single_basis hi _) (single_basis hj _)
  filter_upwards [commutator hp (pairBit i j a) (both x)] with w h d
  unfold raw
  dsimp only
  rw [emit_eq,elem_value _ _ _ _ (basis_product hb (both_basis x))]
  simp only [layer,elem,smul_ad,ad_smul,h,smul_smul,weight]
  change _ = (((linkSign a*parity (pairBit i j a) (both x) : ℤ):ℂ) *
    (d:ℂ)^(level a + degree x)) • string w p _
  rw [Int.cast_mul,pow_add]
  congr 1
  ring

def fire (i j x : ℕ) :=
  raw i j .x x ++ raw i j .y x ++ raw i j .z x

theorem bond_ad (hp : Function.Injective p) {i j : ℕ} (hi : i < 1024)
    (hj : j < 1024) (hne : i ≠ j) (x) :
    ∀ᶠ w in large, ∀ d,
      adOp (aniso d (point w (p i)) (point w (p j))) (elem w p d x) =
      rowOp w p d (fire i j x) := by
  filter_upwards [aniso_eq hp hi hj hne,layer_ad hp hi hj .x x,
    layer_ad hp hi hj .y x,layer_ad hp hi hj .z x] with w he hx hy hz d
  have add (A B C : Op (Site w.L)) : adOp (A+B) C = adOp A C + adOp B C := by
    rw [adOp,adOp,adOp,Matrix.add_mul,Matrix.mul_add]; abel
  rw [he,add,add,hx,hy,hz,fire,row_append,row_append]

end XY.Square.Dots.Prism
