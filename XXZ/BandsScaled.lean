module

public import XXZ.BandsRecords

/-!
# A common integer denominator for the two inverse-dispersion envelopes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

structure PolynomialPrice where
  q₀ : ℤ
  q₁ : ℤ
  q₂ : ℤ
  q₃ : ℤ
  den : ℤ

def PolynomialPrice.real (q : PolynomialPrice) : Cubic :=
  ⟨(q.q₀:ℝ)/q.den,(q.q₁:ℝ)/q.den,(q.q₂:ℝ)/q.den,(q.q₃:ℝ)/q.den⟩

def integralPrice (s : Bool) (l h f : ℤ) : PolynomialPrice :=
  let a := 2*l
  let b := 2*h
  let m := l+h
  let u := m-f
  if s then ⟨(a+b-f)*f,f^2,0,0,8*a*b⟩
  else ⟨(a*b*(m+u)+(m+u)*u^2)*f,(a*b+2*m*u+3*u^2)*f^2,
    (m+3*u)*f^3,f^4,8*m^2*a*b⟩

theorem integral_pos {l h : ℤ} (hl : 0 < l) (hh : 0 < h) (s : Bool) (f : ℤ) :
    0 < (integralPrice s l h f).den := by
  cases s <;> simp only [integralPrice,Bool.false_eq_true,↓reduceIte] <;> positivity

set_option maxHeartbeats 1800000 in
theorem integral_price (s : Bool) {l h f : ℤ} (hl : (0:ℝ) < l) (hh : (0:ℝ) < h)
    (hf : (0:ℝ) < f) :
    (integralPrice s l h f).real =
      (if s then secant else hermite) (2*l/f) (2*h/f) := by
  have hm : 0 < (l:ℝ)+h := add_pos hl hh
  have he : (2*(l:ℝ)/f+2*h/f)/2 = ((l:ℝ)+h)/f := by ring
  cases s <;>
    simp only [integralPrice,PolynomialPrice.real,Bool.false_eq_true,↓reduceIte,secant,hermite,
      Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,Int.cast_pow,Int.cast_zero,zero_div,he]
  all_goals congr 1 <;> field_simp

def invoice (n I J : ℕ) := integralPrice (decide (10 ≤ n)) (bottom n I J) (topGap n I J)
  (4*(precision:ℤ))

theorem invoice_eq (hb : 0 < bottom n I J) (ht : 0 < topGap n I J) :
    (invoice n I J).real = envelope n I J := by
  have hf : (0:ℝ) < ((4*(precision:ℤ):ℤ):ℝ) := by
    push_cast
    exact mul_pos (by norm_num) prec_pos
  rw [invoice,integral_price _ (by exact_mod_cast hb) (by exact_mod_cast ht) hf]
  simp only [envelope,frac,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,decide_eq_true_eq]
  split <;> congr 1 <;> ring

theorem invoice_pos (hb : 0 < bottom n I J) (ht : 0 < topGap n I J) :
    0 < (invoice n I J).den := integral_pos hb ht _ _

end XY.Square.Bands.Ledger
