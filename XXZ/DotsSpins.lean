module

public import XXZ.Pauli
public import XXZ.BoardGate
public import XXZ.NetworkMirror
public import XXZ.MirrorRay
public import XXZ.RebateBond

/-!
# Staggered Pauli products at the isotropic coupling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}

inductive Dye where
  | x | y | z
  deriving DecidableEq, Repr

open Dye

def spin (i : Site L) : Dye → Op (Site L)
  | x => (color L i : ℂ) • sx i
  | y => Complex.I • ((color L i : ℂ) • sy i)
  | z => sz i

theorem herm (i : Site L) (a) : (spin i a)ᴴ = spin i a := by
  cases a <;> simp [spin,xh,yh,zh,Complex.conj_I]

theorem cunit (i : Site L) : (color L i : ℂ) * (color L i : ℂ) = 1 := by
  rw [← Complex.ofReal_mul,color_unit,Complex.ofReal_one]

theorem sq (i : Site L) (a) : spin i a * spin i a = 1 := by
  cases a
  · rw [spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cunit,one_smul,xx]
  · rw [spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul (color L i : ℂ),cunit,one_smul,yy,neg_one_smul,neg_neg]
  · exact zz i

def third : Dye → Dye → Dye
  | x, y | y, x => z
  | x, z | z, x => y
  | _, _ => x

def direct : Dye → Dye → Bool
  | x, y | y, z | z, x => true
  | _, _ => false

theorem times (i : Site L) (a b) (hab : a ≠ b) : spin i a * spin i b =
    (if direct a b then Complex.I else -Complex.I) • spin i (third a b) := by
  cases a <;> cases b <;> try contradiction
  all_goals simp only [spin,third,direct,ite_true,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul,Pulse.Iso.xy,Pulse.Iso.yx,xz,zx,yz,zy,smul_neg,neg_smul]
  · rw [smul_smul (color L i : ℂ),cunit,one_smul]
  · rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  · rw [smul_comm (color L i : ℂ) Complex.I,smul_smul (color L i : ℂ),cunit,one_smul]
  · rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem separate (h : i ≠ j) (a b) : Commute (spin i a) (spin j b) := by
  cases a <;> cases b
  · exact ((xs h).smul_left _).smul_right _
  · exact (((xc h).smul_left _).smul_right _).smul_right _
  · exact (xf h).smul_left _
  · exact ((((xc h.symm).symm).smul_right _).smul_left _).smul_left _
  · exact ((((ys h).smul_left _).smul_left _).smul_right _).smul_right _
  · exact ((yf h).smul_left _).smul_left _
  · exact (xf h.symm).symm.smul_right _
  · exact ((yf h.symm).symm.smul_right _).smul_right _
  · exact zs h

def pair (i j : Site L) := spin i x * spin j x + spin i y * spin j y + spin i z * spin j z

theorem formula (i j : Site L) :
    pair i j = ((color L i : ℂ)*(color L j : ℂ)) • (sx i * sx j - sy i * sy j) +
      sz i * sz j := by
  simp only [pair,spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_assoc]
  rw [mul_right_comm Complex.I (color L j : ℂ),Complex.I_mul_I]
  module

theorem bond (hl : Even (L+3)) (i : Site L) (a : Bool) (t : ℝ) :
    Instrument.piece t (2*t) (2*(2*t)) i (i+project L (step a)) =
    ((t:ℂ)/2) • (pair i (i+project L (step a)) - 1) := by
  rw [Instrument.centered_piece _ _ (neighbor_ne L i a),formula,color_step hl,
    Complex.ofReal_neg,mul_neg,cunit]
  simp only [Instrument.spinX,Instrument.skewY,spinZ,sx,sy,sz_eq,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one, ← Complex.coe_smul]
  push_cast
  module

end XY.Square.Dots
