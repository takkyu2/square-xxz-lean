module

public import XXZ.RadiusUniform
public import XXZ.AimDesign

/-!
# The finite real detector is the tilted two-pin maximum without auxiliary sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}
variable {l : Path p} {w : Index → Cell} {R : ℕ → ℕ}

theorem W_shade (u : Wave (Site L)) (i : Site L) :
    (ev u (W i)).re = -Aim.shade u i := by
  rw [W,ev_smul,Complex.I_mul_re,ev_sub,
    ← show (ladder i false)ᴴ = ladder i true from ladder_adj ..,
    ev_adjoint,Complex.sub_im,Complex.conj_im,Aim.shade]
  ring

theorem trial_eq (q : Parameters) (hs : 0 < s) (v : Cell) (t : ℝ)
    (u : Wave (Site L)) (hu : mass u = 1) :
    (ev u (bare q s (ends L v) (fun _ => 1) (t • dip 1))).re / s =
      (Aim.pins 0 v L 0).score q s⁻¹ t u := by
  rw [bare,ev_add,Complex.add_re,Pin.gen_ev q hu,ev_smul,Complex.re_ofReal_mul,
    Aim.Marks.score,Faint.cost_eq,hu]
  simp only [profile,Fintype.sum_bool,localField,ev_add,Complex.add_re,ev_smul,
    Complex.re_ofReal_mul,mul_one,Aim.x_light,W_shade,Aim.Marks.stack,Aim.Marks.delta,
    Aim.pins,ends,dip,Pi.smul_apply,smul_eq_mul,project_zero,range_zero,sum_empty]
  simp only [ite_true,Bool.false_eq_true,ite_false,mul_neg,one_mul]
  field_simp
  ring

theorem probe_eq (hq : Zone q.1 q.2.1) (hs : 0 < s) (L : ℕ) (v : Cell) (t : ℝ) :
    probe q s L v t = (Aim.pins 0 v L 0).value q s⁻¹ t := by
  have ha := bare_herm q s (ends L v) (fun _ => 1) (t • dip 1)
  rw [probe,rate]
  apply le_antisymm
  · obtain ⟨u,hu,he⟩ := (Pin.peak_spec ha).2
    rw [← he,trial_eq q hs _ _ u hu]
    exact Aim.value_ge hq (inv_nonneg.mpr hs.le) _ _ hu
  obtain ⟨u,hu,he⟩ := Aim.value_at hq (inv_nonneg.mpr hs.le) (Aim.pins 0 v L 0) t
  rw [he,← trial_eq q hs _ _ u hu]
  exact div_le_div_of_nonneg_right ((Pin.peak_spec ha).1 _ hu) hs.le

end XY.Square.Radius
