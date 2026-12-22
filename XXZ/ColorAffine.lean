module

public import XXZ.ColorCross
public import XXZ.StripEnvelope

/-!
# Turning three pressure bounds into certified affine minorants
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

structure Line where
  fixed : ℤ
  slope : ℤ

def Line.eval (L : Line) (K : ℝ) := (L.fixed + L.slope*K)/10000000000

def Sound (L : Line) := ∀ {K : ℝ}, 0 < K →
  ∀ᶠ w in large, w.t=1/2 → w.K=K → L.eval K ≤ pressureTest w

def high : Line := ⟨1442532140,1877031590⟩
def plane : Line := ⟨1777743410,1566149240⟩
def side : Line := ⟨2598297655,721266075⟩
def sidePlane : Line := ⟨2455020940,888871710⟩

theorem high_ok : Sound high := by
  intro K hk
  apply lower
  norm_num [Line.eval,high]
  linarith only [SquareBand.Input.High.line (by norm_num : (0:ℝ) ≤ 1/2) hk.le]

theorem plane_ok : Sound plane := by
  intro K hk
  apply lower
  norm_num [Line.eval,plane]
  linarith only [SquareBand.Input.Plane.line (by norm_num : (0:ℝ) ≤ 1/2) hk.le]

theorem side_ok : Sound side := by
  intro K hk
  apply lower
  norm_num [Line.eval,side]
  linarith only [Neel.turned_high (by norm_num : (0:ℝ) < 1/2) hk.le]

theorem sidePlane_ok : Sound sidePlane := by
  intro K hk
  apply lower
  norm_num [Line.eval,sidePlane]
  linarith only [Neel.turned_plane (by norm_num : (0:ℝ) < 1/2) hk.le]

def admissible (S : Signal) : Bool :=
  decide (0 ≤ S.energy) && decide (0 ≤ S.recip) && decide (0 ≤ S.fee)

def budget (S : Signal) (F : Line) (a : ℝ) :=
  (S.offset:ℝ) + S.energy * F.eval a - (S.recip:ℝ)/a - S.fee * |a-1|

def unit (i : ℤ) := (i:ℝ)/1000

def passes (S : Signal) (F : Line) (i z : ℤ) : Bool :=
  decide (0 < i) &&
    decide ((z-S.offset)*i*10^13 + S.recip*10^16 + S.fee*|i-1000| *i*10^10 ≤
      S.energy*(1000*F.fixed + F.slope*i)*i)

variable {F : Line} {i j z : ℤ}

theorem passes_ok (h : passes S F i z) : (z:ℝ) ≤ budget S F (unit i) := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : (0:ℝ) < i := by exact_mod_cast h.1
  have hl : ((z:ℝ)-(S.offset:ℝ))*i*10^13+S.recip*10^16+S.fee*|(i:ℝ)-1000| *i*10^10 ≤
      S.energy*(1000*(F.fixed:ℝ)+F.slope*i)*i := by exact_mod_cast h.2
  rw [budget,unit,Line.eval,div_sub_one (by norm_num : (1000:ℝ) ≠ 0),abs_div,abs_of_pos
    (by norm_num : (0:ℝ) < 1000)]
  field_simp
  linarith only [hl]

end Curves

end XY.Square.Dots.Prism
