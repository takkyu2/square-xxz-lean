module

public import XXZ.ColorLift

/-!
# Absolute deviation of every nonconstant spin coefficient in a Bernstein row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {F : Line} {i j z : ℤ} {h : ℕ}

def radius (f : ℕ → ℤ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.add (f (Nat.add i m)).natAbs (radius f i m)

def floorBound (f : ℕ → ℤ) (i m z : ℕ) :=
  ∀ (D : Index) (w : World), -(z:ℝ) ≤
    ∑ j ∈ range m, (f (i+j):ℝ) * face D w (idOf (i+j))

variable {f : ℕ → ℤ} {s t p r : ℕ}

theorem radius_ok (f : ℕ → ℤ) (i m : ℕ) : floorBound f i m (radius f i m) := by
  intro D w
  induction m with
  | zero => simp [radius]
  | succ m ih =>
    have hw := abs_mul (f (i+m):ℝ) (face D w (idOf (i+m)))
    have hh := hw.le.trans (mul_le_mul_of_nonneg_left (face_bound D w (idOf (i+m))) (abs_nonneg _))
    rw [mul_one] at hh
    rw [sum_range_succ,radius,Nat.add_eq,Nat.add_eq,Nat.cast_add,
      ← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,neg_add,add_comm]
    exact add_le_add ih (neg_le_of_abs_le hh)

theorem measured (he : radius f s n = p) : floorBound f s n p := he ▸ radius_ok f s n

theorem floorBound.extend (a : floorBound f s n p) (b : floorBound f (s+n) m r) :
    floorBound f s (n+m) (p+r) := by
  intro D w
  rw [sum_range_add,Nat.cast_add,neg_add]
  simp_rw [← Nat.add_assoc]
  exact add_le_add (a D w) (b D w)

def UnitLabel (D : Index) := label (D 0) = []

theorem face_unit (h : UnitLabel D) (w : World) : face D w (idOf 0) = 1 := by
  rw [face,show idOf 0 = 0 by decide,h]
  change (ev w.ψ 1).re = 1
  rw [ev_one,w.hg.1,Complex.ofReal_one,Complex.one_re]

theorem covered_row {B : Edge} (h : UnitLabel D) (hh : floorBound (B.row k) 1 34559 p)
    (hle : (p:ℤ) ≤ B.scalar k + B.row k 0) (w : World) : 0 ≤ B.account D w k := by
  have hw := hh D w
  have hc : (p:ℝ) ≤ B.scalar k + (B.row k 0:ℝ) := by exact_mod_cast hle
  rw [Edge.account,allot,show 34560=34559+1 by decide,sum_range_succ',face_unit h,mul_one]
  simp_rw [add_comm 1] at hw
  linarith only [hw,hc]

end Curves

end XY.Square.Dots.Prism
