module

public import XXZ.BandsWindow

/-!
# Secant and cubic Hermite envelopes for the singular inverse price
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

structure Cubic where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ

def Cubic.atGap (p : Cubic) (h : ℝ) :=
  p.c₀+p.c₁*(1-h)+p.c₂*(1-h)^2+p.c₃*(1-h)^3

def secant (a b : ℝ) : Cubic := ⟨(a+b-1)/(8*a*b),1/(8*a*b),0,0⟩

def hermite (a b : ℝ) : Cubic :=
  let m := (a+b)/2
  let u := m-1
  let den := 8*m^2*a*b
  ⟨(a*b*(m+u)+(m+u)*u^2)/den,(a*b+2*m*u+3*u^2)/den,(m+3*u)/den,1/den⟩

theorem secant_le (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    1/(8*x) ≤ (secant a b).atGap x := by
  have hx' := ha.trans_le hx.1
  have hb := hx'.trans_le hx.2
  simp only [secant,Cubic.atGap,zero_mul,add_zero]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem hermite_le (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    1/(8*x) ≤ (hermite a b).atGap x := by
  have hx' := ha.trans_le hx.1
  have hb := hx'.trans_le hx.2
  let m := (a+b)/2
  have hm : 0 < m := by unfold m; positivity
  have h : 0 ≤ (m-x)^2*(x-a)*(b-x) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2)
  have he : (hermite a b).atGap x =
      ((a*b+(m-x)^2)*(m+(m-x)))/(8*m^2*a*b) := by
    simp only [hermite,Cubic.atGap,m,div_eq_mul_inv]
    ring
  rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold m at *
  linarith only [h]

def Cubic.covers (p : Cubic) (m I J : ℕ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    let h := 1-dispersion (stretch m I x) (stretch m J y)
    1/(8*h) ≤ p.atGap h

def Between (m I J : ℕ) (a b : ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    1-dispersion (stretch m I x) (stretch m J y) ∈ Set.Icc a b

theorem Between.secant (h : Between m I J a b) (ha : 0 < a) : (secant a b).covers m I J :=
  fun x hx y hy => secant_le ha (h x hx y hy)

theorem Between.hermite (h : Between m I J a b) (ha : 0 < a) : (hermite a b).covers m I J :=
  fun x hx y hy => hermite_le ha (h x hx y hy)

end XY.Square.Bands
