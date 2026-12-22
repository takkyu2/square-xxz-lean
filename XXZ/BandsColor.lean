module

public import XXZ.BandsPauli

/-!
# Resolving each centered bond in the three Pauli coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}

theorem z_factor (i : Site L) : sz i = (2:ℂ) • spinZ i := by
  rw [sz_eq,spinZ,smul_sub,smul_smul]
  norm_num [two_smul]

theorem spot_piece (hl : Even (L+3)) (t K : ℝ) (ψ : Wave (Site L)) (i : Site L) (c : Bool) :
    let j := i + project L (step c)
    (ev ψ (piece t K (2*K) i j)).re =
      -(2*t*(spot ψ i j .x + spot ψ i j .y) + K * spot ψ i j .z + K*mass ψ) / 4 := by
  intro j
  have hz : spot ψ i j .z = -4*(ev ψ (spinZ i * spinZ j)).re := by
    have hc : color L i * color L j = -1 := by
      rw [show j = i + project L (step c) from rfl,color_step hl,mul_neg,color_unit]
    rw [spot,hc,Dots.spin,Dots.spin,z_factor,z_factor,two_smul,two_smul]
    simp only [Matrix.add_mul,Matrix.mul_add,ev_add,Complex.add_re]
    ring
  have he := congrArg (fun A => (ev ψ A).re) (Dots.transverse (neighbor_ne L i c))
  change (ev ψ (sx i * sx j - sy i * sy j)).re = (ev ψ ((2:ℂ) • (hop i j + hop j i))).re at he
  rw [two_smul,ev_sub,ev_add,Complex.add_re,Complex.sub_re] at he
  rw [ev_add,Complex.add_re] at he
  rw [center,spot_x,spot_y,hz]
  simp only [ev_add,ev_smul,ev_one,Complex.add_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
    Complex.ofReal_re]
  linear_combination t/2 * he

theorem turns (L : ℕ) : ∃ U V : Op (Site L), IsGate U ∧ IsGate V ∧
    (∀ (ψ : Wave (Site L)) i j, spot (U *ᵥ ψ) i j .x = spot ψ i j .z ∧
      spot (U *ᵥ ψ) i j .y = spot ψ i j .y ∧ spot (U *ᵥ ψ) i j .z = spot ψ i j .x) ∧
    (∀ (ψ : Wave (Site L)) i j, spot (V *ᵥ ψ) i j .x = spot ψ i j .z ∧
      spot (V *ᵥ ψ) i j .y = spot ψ i j .x ∧ spot (V *ᵥ ψ) i j .z = spot ψ i j .y) := by
  obtain ⟨U,hu,hz,hx,hy⟩ := turnXZ L
  obtain ⟨W,hw,wx,wy,wz⟩ := turnXY L
  have he (M : Op (Site L)) (ψ : Wave (Site L)) (A) : ev (M *ᵥ ψ) A = ev ψ (act M A) :=
    ev_post ..
  refine ⟨U,U*W,hu.1,hu.1.mul hw.1,?_,?_⟩
  · simp only [spot,he,hu.1.act_mul,hz,hx,hy,neg_mul_neg,and_self,implies_true]
  simp only [spot,he,act_comp,hu.1.act_mul,hz,hx,hy,neg_mul_neg,hw.1.act_mul,wx,wy,wz,
    and_self,implies_true]

end XY.Square.Bands
