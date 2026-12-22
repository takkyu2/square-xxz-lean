module

public import XXZ.RadiusBare

/-!
# Exact rescaling of a pair detector and its limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}

def ends (L : ℕ) (v : Cell) : Bool → Site L := fun b => if b then project L v else 0

def probe (q : Parameters) (s : ℝ) (L : ℕ) (v : Cell) (t : ℝ) :=
  rate q s (ends L v) (fun _ => 1) (t • dip 1)

def marks (d : Regime U p) (w : ι → Cell) : Marks d Bool :=
  fun i => ends (d.road.L i) (w i)

theorem rescale (q : Parameters) (s : ℝ) (ha : 0 < a) (L : ℕ) (v : Cell) (t : ℝ) :
    a * probe q (a*s) L v t = rate q s (ends L v) (fun _ => a) (t • dip a) := by
  have hh : profile (ends L v) (fun _ => a) (t • dip a) 1 =
      (a:ℂ) • profile (ends L v) (fun _ => 1) (t • dip 1) 1 := by
    rw [profile,profile,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases i <;> simp [localField,dip,smul_add,smul_smul,mul_comm] <;>
      rw [← Complex.ofReal_mul,Complex.coe_smul]
  rw [probe,rate,rate,bare,bare,hh,smul_smul,Complex.ofReal_mul,mul_comm (s:ℂ),
    mul_comm a s,← div_div]
  rw [mul_div_cancel₀ _ ha.ne']

theorem signal_value (d : Regime U p) (J : Marks d Bool) (t a : ℝ) :
    Sources.price d J (fun _ => a) (t • dip a) = 2*a + Network.signal d J t a := by
  rw [Network.signal,Network.gain,Fintype.sum_bool]
  ring

theorem probe_limit (d : Regime U p) (hm : 0 < magnetization p)
    (w : ι → Cell) (ha : 0 < a) (t : ℝ) :
    Tendsto (fun i => a * probe (d.road.z i) (a*d.s i) (d.road.L i) (w i) t)
      U (𝓝 ((2*a+Network.signal d (marks d w) t a) * magnetization p)) := by
  simp only [rescale _ _ ha,← signal_value]
  exact rate_limit d hm (marks d w) _ _

theorem probe_one (d : Regime U p) (hm : 0 < magnetization p)
    (w : ι → Cell) (t : ℝ) :
    Tendsto (fun i => probe (d.road.z i) (d.s i) (d.road.L i) (w i) t)
      U (𝓝 ((2+Network.signal d (marks d w) t 1) * magnetization p)) := by
  simpa only [one_mul,mul_one] using probe_limit d hm w zero_lt_one t

end XY.Square.Radius
