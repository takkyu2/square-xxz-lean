module

public import XXZ.ColorRigid
public import XXZ.ColorPositive

/-!
# Covariance and symmetry of the three forms in a fixed charge class
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

variable {f : Cell → Cell} {e : Equiv.Perm (Site w.L)} {g : ℝ} {a : Bool}

def same (a : Bool) (x : Atom) := Dots.charge (x.keys.map Prod.snd) = a

theorem same.shifted (hx : same a x) (f) : same a (shift f x) := by
  simpa [same,shift,Function.comp_def,Prod.map] using hx

theorem move_matrix (h : Lift w f e g) (ha : same a x) :
    MovesOp e (matrix w x) (factor g a • matrix w (shift f x)) := by
  have hh := ((h.run_move x.keys).smul (twist x.keys.length)).smul (x.sign:ℂ)
  unfold same at ha
  rw [ha,smul_comm (twist _),smul_comm (x.sign:ℂ) (factor _ _)] at hh
  simpa only [matrix,shift,List.length_map] using hh

theorem regular_shift (hf : Rigid f) (w : World) (hx : same a x) (hy : same a y) :
    regular w (shift f x) (shift f y) = regular w x y := by
  obtain ⟨e,g,h,hs⟩ := hf w
  have hh (u v) : br (move e u) (move e v) = br u v :=
    Equiv.sum_comp (actConfig e) (fun σ => conj (u σ)*(v σ))
  have hz := hh (matrix w x *ᵥ w.ψ) (matrix w y *ᵥ w.ψ)
  rw [← move_matrix h hx,← move_matrix h hy,h.fixed,br_adj,br_adj,mulVec_mulVec,
    mulVec_mulVec,br_ev,br_ev,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Complex.star_def,
    factor_conj,smul_smul,factor_sq h.unit,one_smul] at hz
  exact congrArg Complex.re hz

theorem gap_shift (hf : Rigid f) (w : World) (hx : same a x) (hy : same a y) :
    pulse w (matrix w (shift f x)) (matrix w (shift f y)) =
      pulse w (matrix w x) (matrix w y) := by
  obtain ⟨e,g,h,hs⟩ := hf w
  have he := (move_pulse hs h.fixed (move_matrix h hx) (move_matrix h hy)).symm
  rw [pulse,pulse,gen,gen,ad_smul,smul_comm (w.t:ℂ)⁻¹ (factor g a),conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,Complex.star_def,factor_conj,smul_smul,
    factor_sq h.unit,one_smul] at he
  exact he

theorem symmetric (w) (hx : fits p x) (hy : fits p y) : Q p w x y = Q p w y x := by
  rw [Q,Q]
  cases p.flavor
  · exact regular_sym ..
  · exact pulse_sym ..
  have he : convert x y = convert y x := by
    cases h : parity x <;> cases k : parity y <;> simp [convert,h,k]
  have hh := regular_shift rigid_wall w (show same p.charged x from hx.2.1)
    ((show same p.charged y from hy.2.1).shifted wall)
  rw [shift_twice (f:=wall) (by intro v; simp [wall])] at hh
  change reflected w x y = reflected w y x
  rw [reflected,reflected,he,← hh,regular_sym]

end XY.Square.Dots.SpinForm
