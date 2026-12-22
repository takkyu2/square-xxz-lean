module

public import XXZ.ColorThermo
public import XXZ.CohortTests

/-!
# Energy coefficient of the two nearest-neighbour labels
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

open Bands.Spins Bands.Ledger

namespace Planar

def nearX (D : Index) (x : ℕ) :=
  decide (place home (label (D (idOf x))) = [(0,.x),(step false,.x)] ∨
    place home (label (D (idOf x))) = [(0,.x),(step true,.x)])

theorem nearX_value {x} (h : nearX D x) (w : World) :
    face D w (idOf x) = -2*target w+2*zBond w := by
  rw [face,read]
  have he (b) : (ev w.ψ (run w [(0,.x),(step b,.x)])).re = -2*target w+2*zBond w := by
    let p : ℕ → Cell := fun n => if n=0 then 0 else step b
    have hr := rot_letters w p [(0,.x),(1,.x)]
    simp [p,place,run,swapXY,shade,countY,offset,ink,point] at hr ⊢
    have ha := nearest w 0 b
    simp only [pair,ev_add,Complex.add_re,zero_add] at ha
    have hb := nearest_z w 0 b
    simp only [zero_add,zz] at hb
    linarith only [ha,hb,congrArg Complex.re hr]
  rcases of_decide_eq_true h with h|h
  · rw [h,he]
  rw [h,he]

def compensated (x z : ℕ) (e : ℤ) : Terms :=
  [(idx 0 (idOf x),2*e),(idx 1 (idOf z),e)]

theorem compensated_eq {x z} (hx : nearX D x) (hz : first D z) (e : ℤ) (w) :
    suma (compensated x z e) (mon D w (ratio w)) =
      -(4*(e:ℝ)*pressureTest w) := by
  simp only [compensated,suma,total_cons,total_nil,add_zero,at_idx,nearX_value hx,first_value hz,
    Int.cast_mul,Int.cast_ofNat,pressureTest]
  ring

theorem credit {l : Terms} {x z} (hx : nearX D x) (hz : first D z)
    (h : Owed D A c e k l) (t : ℤ) :
    Owed D A c (e+t) k (l ++ compensated x z t) := by
  filter_upwards [h] with w hw
  rw [plus_sum,compensated_eq hx hz,Int.cast_add]
  linarith only [hw]

def test (j : ℤ) : Test := {plan950 with z := j}

theorem accepted_test (j : ℤ) (hj : mix j ∈ Set.Icc (0:ℝ) 1) :
    (test j).Accepted Polys.library := by
  obtain ⟨ha,hb,hc,hd,_,he⟩ := accepted950
  exact ⟨ha,hb,hc,hd,hj,he⟩

theorem reweight {l : Terms} (h : Owed D plan950 c e k l) (j : ℤ) :
    Owed D (test j) c e k l := h

end Planar

end XY.Square.Dots.Prism
