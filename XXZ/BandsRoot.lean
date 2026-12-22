module

public import XXZ.BandsFormula

/-!
# Integer dyadic enclosures by a checked square root
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def precision : ℕ := 2^112

theorem prec_pos : (0:ℝ) < precision := by unfold precision; positivity

structure Hull where
  lo : ℤ
  hi : ℤ

def Hull.fits (s : Hull) (x : ℝ) := (s.lo:ℝ) ≤ precision*x ∧ precision*x ≤ (s.hi:ℝ)
abbrev closeHull (s : Hull) := s.hi - s.lo ≤ 2^20

structure Radius where
  low : ℕ
  high : ℕ

def Radius.hull (s : Radius) : Hull := ⟨(s.low:ℤ)-precision,(s.high:ℤ)-precision⟩

def squareTest (p : Radius) (l u : ℕ) : Bool :=
  Nat.ble (l*l) (p.low*2^111) && Nat.ble (p.high*2^111) (u*u)

theorem squareTest_ok {p : Radius} (h : p.hull.fits (2*x^2-1)) (hx : 0 ≤ x)
    (ht : squareTest p n m) :
    (n:ℝ) ≤ precision*x ∧ precision*x ≤ (m:ℝ) := by
  simp only [squareTest,Bool.and_eq_true,Nat.ble_eq] at ht
  have ha : (n:ℝ)*n ≤ p.low*2^111 := by exact_mod_cast ht.1
  have hb : (p.high:ℝ)*2^111 ≤ m*m := by exact_mod_cast ht.2
  simp only [Radius.hull,Hull.fits,Int.cast_sub,Int.cast_natCast] at h
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg prec_pos.le hx)
    norm_num [precision] at h ⊢
    linarith only [ha,h.1]
  apply le_of_sq_le_sq _ (by positivity)
  norm_num [precision] at h ⊢
  linarith only [hb,h.2]

def positiveTest (p s : Radius) : Bool :=
  Nat.ble precision s.low && Nat.ble precision s.high &&
    squareTest p (s.low-precision) (s.high-precision)

def negativeTest (p s : Radius) : Bool :=
  Nat.ble s.high precision && Nat.ble s.low precision &&
    squareTest p (precision-s.high) (precision-s.low)

theorem positiveTest_ok {p s : Radius} (h : p.hull.fits (2*x^2-1)) (hx : 0 ≤ x)
    (ht : positiveTest p s) : s.hull.fits x := by
  simp only [positiveTest,Bool.and_eq_true,Nat.ble_eq] at ht
  have hh := squareTest_ok h hx ht.2
  rw [Nat.cast_sub ht.1.1,Nat.cast_sub ht.1.2] at hh
  simpa only [Radius.hull,Hull.fits,Int.cast_sub,Int.cast_natCast] using hh

theorem negativeTest_ok {p s : Radius} (h : p.hull.fits (2*x^2-1)) (hx : 0 ≤ x)
    (ht : negativeTest p s) : s.hull.fits (-x) := by
  simp only [negativeTest,Bool.and_eq_true,Nat.ble_eq] at ht
  have hh := squareTest_ok h hx ht.2
  rw [Nat.cast_sub ht.1.1,Nat.cast_sub ht.1.2] at hh
  simp only [Radius.hull,Hull.fits,Int.cast_sub,Int.cast_natCast,mul_neg]
  exact ⟨by linarith only [hh.2],by linarith only [hh.1]⟩

end XY.Square.Bands
