module

public import XXZ.RadiusBound

/-!
# Using a large real tilt to test every vector of small total excess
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

theorem tilt_bound (hq : Zone q.1 q.2.1) (hs : 0 < s)
    (hl : probe q s L v t < 5) (u : Wave (Site L)) (hu : mass u = 1)
    (hc : Faint.cost q u ≤ s) :
    t * (Aim.shade u 0 - Aim.shade u (project L v)) < 10 := by
  rw [probe_eq hq hs] at hl
  have hh := (Aim.value_ge hq (inv_nonneg.mpr hs.le) (Aim.pins 0 v L 0) t hu).trans_lt hl
  simp only [Aim.Marks.score,Aim.Marks.delta,Aim.Marks.stack,Aim.pins,
    range_zero,sum_empty,zero_add,project_zero] at hh
  have he := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hs.le)
  rw [inv_mul_cancel₀ hs.ne'] at he
  have hb (i : Site L) : -1 ≤ Aim.light u i :=
    (abs_le.mp ((Aim.light_bound u i).trans_eq hu)).1
  linarith only [hh,he,hb 0,hb (project L v)]

theorem shade_bound (hq : Zone q.1 q.2.1) (hs : 0 < s) (he : 0 < ε)
    (hl : probe q s L v (10/ε) < 5) (hr : probe q s L v (-(10/ε)) < 5)
    (u : Wave (Site L)) (hu : mass u = 1) (hc : Faint.cost q u ≤ s) :
    |(ev u (ladder 0 false)).im - (ev u (ladder (project L v) false)).im| < ε/2 := by
  have h₁ := tilt_bound hq hs hl u hu hc
  have h₂ := tilt_bound hq hs hr u hu hc
  rw [div_mul_eq_mul_div,div_lt_iff₀ he] at h₁
  rw [neg_mul,div_mul_eq_mul_div,← neg_div,div_lt_iff₀ he] at h₂
  unfold Aim.shade at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂]

theorem vector (hq : Zone q.1 q.2.1) (hs : 0 < s) (he : 0 < ε)
    (hl : probe q s L v (10/ε) < 5) (hr : probe q s L v (-(10/ε)) < 5)
    (u : Wave (Site L)) (hu : mass u = 1) (hc : Faint.cost q u ≤ s) :
    ‖ev u (ladder 0 false) - ev u (ladder (project L v) false)‖ < ε := by
  have hi := shade_bound hq hs he hl hr u hu hc
  have hh := shade_bound hq hs he hl hr (Ray.quarter u)
    ((Ray.quarter_norm u).trans hu) (by rwa [Aim.rotated_cost])
  simp only [Ray.quarter_ladder,Bool.false_eq_true,ite_false,Complex.I_mul_im] at hh
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re,Complex.sub_im]
  linarith only [hi,hh]

theorem moving (hq : Zone q.1 q.2.1) (hs : 0 < s) (he : 0 < ε)
    (hl : probe q s L v (10/ε) < 5) (hr : probe q s L v (-(10/ε)) < 5)
    (u : Wave (Site L)) (hu : mass u = 1) (hc : Faint.cost q u ≤ s) (x : Site L) :
    ‖ev u (ladder x false) - ev u (ladder (x + project L v) false)‖ < ε := by
  have hw : Faint.cost q (translate L (-x) u) ≤ s := by
    rwa [Faint.cost_eq,translate_energy,show mass (translate L (-x) u) = mass u from move_mass _ _,
      ← Faint.cost_eq]
  have hh := vector hq hs he hl hr (translate L (-x) u) ((move_mass _ _).trans hu) hw
  rwa [Aim.trans_eval,Aim.trans_eval,add_zero] at hh

end XY.Square.Radius
