module

public import XXZ.PrismSum

/-!
# Signed terms for a pair of unscaled spin monomials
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

variable {D : Index} {k j : ℕ} {s : ℤ} {u' : Mask}

def term (τ : Tickets D) (k : ℕ) (s : ℤ) (u : Mask) (j : ℕ) : Page :=
  let a := τ.data j
  ⟨Nat.blt j τ.size && equals u (stripe D a),[(idx k (idOf a),Int.mul s (signOf D a))]⟩

theorem term_ok (τ : Tickets D) (k s u j) :
    Valid D (term τ k s u j) (fun w d => (s:ℝ)*d^k*measured w home u) := by
  intro h
  simp only [term,Bool.and_eq_true,Nat.blt_eq,equals_iff] at h
  filter_upwards [ticket (τ.get h.1)] with w hw d
  simp only [term,suma,total_cons,total_nil,add_zero,at_idx,h.2,hw]
  change ((s * signOf D (τ.data j):ℤ):ℝ) * _ = _
  rw [Int.cast_mul]
  ring

def sgnPair (x y : ℕ) :=
  Int.mul (twistSign (both x) (both x)) (twistSign (both x) (both y))

def targetPair (x y : ℕ) := product (both x) (both y)
def sumDegree (x y : ℕ) := Nat.add (degree x) (degree y)
def skew (u : Mask) : Bool := twistSign u u == -1

def element (w : World) (d : ℝ) (x y : ℕ) :=
  (ev w.ψ ((elem w home d x)ᴴ * elem w home d y)).re

theorem pair_element (x y : ℕ) :
    ∀ᶠ w in large, ∀ d, element w d x y =
      (sgnPair x y:ℝ)*d^(sumDegree x y)*measured w home (targetPair x y) := by
  filter_upwards [adj home_inj (both x),product_eq home_inj (both x) (both y)] with w ha hb d
  rw [element,elem,elem,conjTranspose_smul,Complex.star_def,map_pow,Complex.conj_ofReal,ha,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hb,ev_smul,ev_smul,ev_smul,ev_smul,
    ← measure_complex]
  change _ = ((twistSign (both x) (both x)*twistSign (both x) (both y):ℤ):ℝ) *
    d^(degree x + degree y)*measured w home (product (both x) (both y))
  rw [Int.cast_mul,pow_add,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_intCast,← Complex.ofReal_intCast]
  simp only [Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

def score (w : World) (d : ℝ) (a b : ℕ × ℤ) :=
  (a.2:ℝ) * (b.2:ℝ) * element w d a.1 b.1

def fare (τ : Tickets D) (a b : ℕ × ℤ) (j : ℕ) :=
  term τ (sumDegree a.1 b.1) (Int.mul (Int.mul a.2 b.2) (sgnPair a.1 b.1))
    (targetPair a.1 b.1) j

theorem fare_ok (τ : Tickets D) (a b : ℕ × ℤ) (j : ℕ) :
    Valid D (fare τ a b j) (fun w d => score w d a b) := by
  intro h
  filter_upwards [term_ok τ _ _ _ _ h,pair_element a.1 b.1] with w hw he d
  rw [fare,hw,score,he]
  change ((a.2*b.2*sgnPair a.1 b.1:ℤ):ℝ) * _ * _ = _
  rw [Int.cast_mul,Int.cast_mul]
  ring

theorem skip {a b : ℕ × ℤ} (h : skew (targetPair a.1 b.1)) :
    ∀ᶠ w in large, ∀ d, score w d a b = 0 := by
  filter_upwards [skew_ev home_inj (u:=targetPair a.1 b.1) (beq_iff_eq.mp h),
    pair_element a.1 b.1] with w hw he d
  rw [score,he,hw,mul_zero,mul_zero]

end XY.Square.Dots.Prism
