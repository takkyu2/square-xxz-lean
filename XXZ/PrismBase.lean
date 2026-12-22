module

public import XXZ.TraceWorld
public import XXZ.AtlasDebit

/-!
# Spatial profiles at arbitrary positive repulsion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Mirror

theorem representative (ht : 0 < t) (hk : 0 < K) (hl : Even (L+3)) :
    ∃ ψ, Ground t K (2*K) L ψ ∧ ((Mirror.line hl false 0).pack ψ).PosSemidef := by
  obtain ⟨v,hv⟩ := exists_ground t K (2*K) L
  let d := Mirror.line hl false (0 : Site L)
  have hg := first_ground hl ht.le hk.le hv.toField false 0
  refine ⟨d.first v,⟨hg.unit,?_⟩,by rw [Cut.pack_first]; exact left_pos _⟩
  intro u hu
  have he := congrArg Complex.re hg.ev_zero
  have hb := hg.lower u
  rw [gap_zero_field,ev_shifted,hg.unit,mul_one,Complex.zero_re,sub_eq_zero] at he
  rw [gap_zero_field,ev_shifted,hu,mul_one] at hb
  exact he.le.trans (sub_nonneg.mp hb)

def zz (i j : Site L) := Dots.spin i .z * Dots.spin j .z

def aniso (d : ℝ) (i j : Site L) := Dots.pair i j + ((d:ℂ)-1) • zz i j

def ratio (w : World) := w.K/(2*w.t)

theorem ratio_pos (w : World) : 0 < ratio w :=
  div_pos w.hk (by have := w.ht; positivity)

theorem ratio_mul (w : World) : 2*w.t * ratio w = w.K :=
  mul_div_cancel₀ _ (by have := w.ht; positivity)

theorem uniform_bond (hl : Even (L+3)) (i : Site L) (a : Bool) (t d : ℝ) :
    piece t (2*t*d) (2*(2*t*d)) i (i+project L (step a)) =
    ((t:ℂ)/2) • (aniso d i (i+project L (step a)) - (d:ℂ) • 1) := by
  rw [centered_piece _ _ (neighbor_ne L i a),aniso,Dots.formula,color_step hl,
    Complex.ofReal_neg,mul_neg,cunit]
  simp only [zz,Dots.spin,Instrument.spinX,Instrument.skewY,spinZ,sx,sy,sz_eq,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,← Complex.coe_smul]
  push_cast
  module

theorem piece_eq (w : World) (e : Site w.L × Bool) :
    indexed w.L (piece w.t w.K (2*w.K)) e =
    ((w.t:ℂ)/2) • (indexed w.L (aniso (ratio w)) e - (ratio w:ℂ) • 1) := by
  simpa only [ratio_mul,indexed] using uniform_bond w.hl e.1 e.2 w.t (ratio w)

theorem zz_adj (h : i ≠ j) : (zz i j)ᴴ = zz i j := by
  rw [zz,conjTranspose_mul,herm,herm,(separate h.symm .z .z).eq]

theorem aniso_adj (h : i ≠ j) (d : ℝ) : (aniso d i j)ᴴ = aniso d i j := by
  simp [aniso,pair_adj h,zz_adj h]

end XY.Square.Dots.Prism
