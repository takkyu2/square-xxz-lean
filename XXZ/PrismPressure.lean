module

public import XXZ.PrismBase

/-!
# Centered pressure for the anisotropic functional
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

def vertical (w : World) (x y : Cell) := zz (point w x) (point w y)

theorem vertical_ev {f : Cell → Cell} (h : Motion w f) (x y) :
    ev w.ψ (vertical w (f x) (f y)) = ev w.ψ (vertical w x y) := by
  obtain ⟨e,g,hh⟩ := h.lift
  have hx := ((hh.ink_move x .z).mul (hh.ink_move y .z)).expectation w.ψ
  simpa only [vertical,zz,ink,hh.fixed,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    factor_sq hh.unit,one_smul] using hx

def zBond (w : World) : ℝ := -(ev w.ψ (vertical w 0 (step false))).re / 4

theorem nearest_z (w : World) (i : Site w.L) (b : Bool) :
    (ev w.ψ (zz i (i+project w.L (step b)))).re = -4*zBond w := by
  have e := vertical_ev (Motion.translate w (liftSite w.L i)) 0 (step b)
  simp only [vertical,point,plus,add_zero,project_add,CellOrder.lifted,project_zero] at e
  rw [e]
  unfold zBond vertical point
  rw [project_zero]
  cases b
  · ring
  have hd := vertical_ev (Motion.diagonal w) 0 (step false)
  change ev w.ψ (zz (project w.L 0) (project w.L (step true))) = _ at hd
  simp only [project_zero,vertical,point] at hd
  rw [hd]
  ring

def pressureTest (w : World) := target w + (ratio w-1)*zBond w

theorem finite (w : World) :
    boxPressure w.t w.K (2*w.K) w.L = w.t*(ratio w+4*pressureTest w) := by
  have he (e : Site w.L × Bool) :
      (ev w.ψ (indexed w.L (piece w.t w.K (2*w.K)) e)).re =
        w.t/2*(-4*pressureTest w-ratio w) := by
    rw [piece_eq,ev_smul,ev_sub,ev_smul,ev_one,w.hg.1,Complex.ofReal_one,mul_one,
      show (w.t:ℂ)/2 = ((w.t/2:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
      Complex.sub_re,Complex.ofReal_re,indexed,aniso,ev_add,Complex.add_re,nearest,
      ev_smul,show (ratio w:ℂ)-1 = ((ratio w-1:ℝ):ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul,nearest_z,pressureTest]
    ring
  rw [w.hg.pressure,energy,box_eq,ev_sum,Complex.re_sum]
  simp only [he,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [show ((Fintype.card (Coord w.L)):ℝ)*Fintype.card (Coord w.L) = volume w.L by
    simp [volume,Site]]
  have hv := volume_pos w.L
  field_simp
  ring

theorem lower {u : ℝ} (h : 2*u < pressure (1/2) K (2*K) - K/2) :
    ∀ᶠ w in large, w.t=1/2 → w.K=K → u ≤ pressureTest w := by
  have hp : K/2+2*u < pressure (1/2) K (2*K) := by linarith
  have he := (box_pressure_limit (1/2) K (2*K)).eventually (lt_mem_nhds hp)
  filter_upwards [(show Tendsto World.L large atTop from tendsto_comap).eventually he] with w hw ht hk
  have hb := finite w
  rw [ht,hk,show ratio w=K by rw [ratio,ht,hk]; ring] at hb
  rw [hb] at hw
  linarith only [hw]

end XY.Square.Dots.Prism
