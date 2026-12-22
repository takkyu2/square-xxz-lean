module

public import XXZ.DotsMotion

/-!
# Nearest-neighbor moment and the full thermodynamic pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {x y : Cell} {f : Cell → Cell}

def target (w : World) : ℝ := -(ev w.ψ (link w 0 (step false))).re / 4

theorem nearest (w : World) (i : Site w.L) (b : Bool) :
    (ev w.ψ (pair i (i+project w.L (step b)))).re = -4*target w := by
  have e := (Motion.translate w (liftSite w.L i)).link_ev 0 (step b)
  simp only [link,point,plus,add_zero,project_add,CellOrder.lifted,project_zero] at e
  rw [e]
  unfold target link point
  rw [project_zero]
  cases b
  · ring
  have hd := (Motion.diagonal w).link_ev 0 (step false)
  change ev w.ψ (pair (project w.L 0) (project w.L (step true))) = _ at hd
  simp only [project_zero,link,point] at hd
  rw [hd]
  ring

theorem box (w : World) (hi : w.Iso) :
    boxPressure w.t (2*w.t) (2*(2*w.t)) w.L = w.t*(1+4*target w) := by
  have he (e : Site w.L × Bool) :
      (ev w.ψ (Instrument.indexed w.L
        (Instrument.piece w.t (2*w.t) (2*(2*w.t))) e)).re = w.t/2*(-4*target w-1) := by
    rw [Instrument.indexed,bond w.hl,ev_smul,ev_sub,ev_one,w.hg.1,Complex.ofReal_one,
      show (w.t:ℂ)/2 = ((w.t/2:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
      Complex.sub_re,nearest,Complex.one_re]
  rw [(w.at_iso hi).pressure,energy,Instrument.box_eq,ev_sum,Complex.re_sum]
  simp only [he,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [show ((Fintype.card (Coord w.L)):ℝ)*Fintype.card (Coord w.L) = volume w.L by
    simp [volume,Site]]
  have hv := volume_pos w.L
  field_simp
  ring

theorem to_pressure {C : ℝ} (hc : ∀ᶠ w in large, w.Iso → target w ≤ C) (ht : 0 < t) :
    pressure t (2*t) (2*(2*t)) ≤ t*(1+4*C) := by
  have hd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  apply le_of_tendsto ((box_pressure_limit _ _ _).comp hd)
  filter_upwards [hd.eventually (from_boxes hc)] with n hn
  have hl : Even (2*n+1+3) := ⟨n+2,by omega⟩
  obtain ⟨v,hv,hp⟩ := choose ht hl
  let w : World := ⟨_,_,v,ht,hl,2*t,by positivity,hv,hp⟩
  change boxPressure w.t (2*w.t) (2*(2*w.t)) w.L ≤ _
  rw [box w rfl]
  exact mul_le_mul_of_nonneg_left (by linarith only [hn w rfl rfl]) ht.le

end XY.Square.Dots
