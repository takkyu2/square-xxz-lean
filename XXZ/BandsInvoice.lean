module

public import XXZ.BandsScaled

/-!
# Price of a harmonic combination with a certified error allowance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

abbrev Sheet := ℕ → ℕ → ℤ

def tableDen : ℤ := 2*(avgDen:ℤ)^2

theorem table_pos : (0:ℝ) < tableDen := by
  unfold tableDen avgDen qBase precision
  positivity

def whole (h : Sheet) : Harmonics :=
  fun z => (h z.1.natAbs z.2.natAbs:ℝ) / tableDen

def polyCost (q : PolynomialPrice) (h : Sheet) :=
  16*q.q₀*h 0 0+16*q.q₁*h 1 0+4*q.q₂*(h 0 0+h 2 0+2*h 1 1)+
    q.q₃*(9*h 1 0+h 3 0+6*h 2 1)

def polySize (q : PolynomialPrice) := |q.q₀|+|q.q₁|+|q.q₂|+|q.q₃|

def invoiceTotal (q : PolynomialPrice) (h : Sheet) (s : ℤ) :=
  10^21 * polyCost q h + 80 * polySize q * s * tableDen

def invoiceDen (q : PolynomialPrice) := 16 * (10:ℤ)^21 * q.den

def costUp (q : PolynomialPrice) (h : Sheet) (s : ℤ) :=
  -(-invoiceTotal q h s / invoiceDen q)

theorem poly_price {q : PolynomialPrice} (hq : 0 < q.den) (h : Sheet) :
    q.real.charge (whole h) = (polyCost q h:ℝ) / (16*q.den*tableDen) := by
  have hp : (0:ℝ) < q.den := by exact_mod_cast hq
  have := table_pos
  change (q.real.c₀ * whole h (0,0) + q.real.c₁ * whole h (1,0) +
    q.real.c₂ * second (whole h) + q.real.c₃ * third (whole h)) = _
  norm_num [second,third,whole,PolynomialPrice.real,polyCost]
  field_simp
  ring

theorem poly_margin {q : PolynomialPrice} (hq : 0 < q.den) :
    q.real.margin = (polySize q:ℝ) / q.den * (5/10^21) := by
  have hp : (0:ℝ) < q.den := by exact_mod_cast hq
  simp only [Cubic.margin,PolynomialPrice.real,abs_div,abs_of_pos hp,polySize,
    Int.cast_add,Int.cast_abs,add_div]

theorem price_up {q : PolynomialPrice} (hq : 0 < q.den) (h : Sheet) (s : ℤ) :
    invoiceTotal q h s ≤ costUp q h s * invoiceDen q := by
  have hp : 0 < invoiceDen q := by unfold invoiceDen; positivity
  rw [costUp,neg_mul,← neg_le_neg_iff,neg_neg]
  exact Int.ediv_mul_le _ hp.ne'

theorem price_bound {q : PolynomialPrice} (hq : 0 < q.den) (h : Sheet) (s : ℤ) :
    q.real.charge (whole h) + s * q.real.margin ≤ (costUp q h s:ℝ) / tableDen := by
  have hp : (0:ℝ) < q.den := by exact_mod_cast hq
  have := table_pos
  rw [poly_price hq,poly_margin hq]
  have hh : (invoiceTotal q h s:ℝ) ≤ (costUp q h s:ℝ) * invoiceDen q := by
    exact_mod_cast price_up hq h s
  simp only [invoiceTotal,invoiceDen,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] at hh
  field_simp
  linarith only [hh]

end XY.Square.Bands.Ledger
