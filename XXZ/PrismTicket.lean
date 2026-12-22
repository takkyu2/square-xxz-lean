module

public import XXZ.PrismTag

/-!
# Real coordinates from checked monochrome or mixed spin words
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

theorem home_inj : Function.Injective home := locate_inj _

def idOf (a : ℕ) := Nat.land a 1048575
def turnOf (a : ℕ) := a.testBit 20
def mapOf (a : ℕ) := motion (Nat.shiftRight a 21)
def sitesOf (a : ℕ) := Nat.shiftRight a 36

def proto (D : Index) (a : ℕ) := label (D (idOf a))
def original (D : Index) (a : ℕ) := turned (turnOf a) (proto D a)
def placed (D : Index) (a : ℕ) := copied (sitesOf a) (original D a)
def signOf (D : Index) (a : ℕ) := Dots.coeff (countY (placed D a))
def stripe (D : Index) (a : ℕ) := code (placed D a)

def admissible (D : Index) (a : ℕ) :=
  balanced (proto D a) && agrees (mapOf a) (sitesOf a) (original D a) &&
    clear (placed D a) && signOf D a != 0

theorem coeff_unit (n : ℕ) (h : Dots.coeff n ≠ 0) :
    (Dots.coeff n:ℝ) * (Dots.coeff n:ℝ) = 1 := by
  simp only [Dots.coeff,cond_eq_ite] at *
  split_ifs at * <;> norm_num at *

theorem ticket {D : Index} {a : ℕ} (h : admissible D a) :
    ∀ᶠ w in large, measured w home (stripe D a) =
      (signOf D a:ℝ) * face D w (idOf a) := by
  simp only [admissible,Bool.and_eq_true,bne_iff_ne] at h
  filter_upwards [letters home_inj h.1.2] with w hw
  have he : ev w.ψ (run w (place home (placed D a))) =
      ev w.ψ (run w (place home (proto D a))) :=
    image_letters (b:=turnOf a) (move w (Nat.shiftRight a 21)) h.1.1.1 h.1.1.2
  rw [hw,ev_smul,← measure_complex] at he
  have hr : face D w (idOf a) =
      (signOf D a:ℝ)*measured w home (stripe D a) := by
    change (ev w.ψ (run w (place home (proto D a)))).re = _
    rw [← he,Complex.mul_re,pow_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  rw [hr,← mul_assoc,signOf,coeff_unit _ h.2,one_mul]

abbrev Tickets (D : Index) := Atlas.Checked (admissible D)

def equals (u v : Mask) := Nat.beq u.1 v.1 && Nat.beq u.2 v.2

theorem equals_iff {u v : Mask} : equals u v = true ↔ u = v := by
  simp only [equals,Nat.beq_eq,Bool.and_eq_true,Prod.ext_iff]

end XY.Square.Dots.Prism
