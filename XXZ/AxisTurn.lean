module

public import XXZ.CornerMoment
public import XXZ.Affinity

/-!
# Staggered change of quantization axis and the two positive flip rates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

def q := Real.sqrt (1/2)
theorem q2 : q^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem qu : q^2+q^2=1 := by rw [q2]; norm_num

def change (ω : State) := gauge (spin q q ω)

theorem change_repeat (h : Repeats 1 ω) : Repeats 1 (change ω) :=
  gauge_period Pulse.Axis.four (spin_period qu h)

theorem onto (h : TI ω) : ∃ η, Repeats 1 η ∧ change η = ω := by
  have he : q^2 + (-q)^2 = 1 := by simpa using qu
  have hp : Repeats 1 ω := ⟨h.1,fun _ => h.2 _⟩
  refine ⟨_,spin_period he (gauge_period Pulse.Axis.four hp),?_⟩
  have hh := reverse_spin he (gauge_local h.1)
  rw [neg_neg] at hh
  rw [change,hh,gauge_twice]

def double (m : Table X) (x y : X) := (m [(x,false),(y,false)]).re

theorem spin_half (ω : State) (x : Cell) (c : Bool) (u : Word Cell) :
    spin q q ω ((x,c)::u) = (spin q q (prependWord [(x,c)] ω) u -
    spin q q (prependWord [(x,!c)] ω) u + spin q q ω u -
    2 * spin q q (prependWord [(x,true),(x,false)] ω) u) / 2 := by
  rw [spin,← pow_two (q:ℂ),← Complex.ofReal_pow,q2]
  push_cast
  ring

theorem onsite (h : Local ω) (x : Cell) : change ω [(x,false)] =
    signAt x * (((1/2-(corr ω x x).re : ℝ) : ℂ) + Complex.I * (ω [(x,false)]).im) := by
  rw [change,gauge_b,spin_b h,← pow_two (q:ℂ),← Complex.ofReal_pow,q2]
  congr 1
  push_cast
  apply Complex.ext <;> simp <;> ring

theorem holes (h : Local ω) (hn : x ≠ y) :
    (ω [(x,false),(y,true)]).re = (corr ω x y).re ∧
    (ω [(x,true),(y,true)]).re = double ω x y := by
  refine ⟨local_holes_pair h hn,?_⟩
  have he : ω [(x,true),(y,true)] = conj (ω [(y,false),(x,false)]) :=
    h.valid.conj [(y,false),(x,false)]
  have hb := h.valid.swap (u := [(y,false)]) (v := [(x,false)]) (by simp [sites,hn.symm])
  rw [he,Complex.conj_re]
  exact congrArg Complex.re hb

theorem sum_spin (h : Local ω) (hn : x ≠ y) :
    (corr (spin q q ω) x y).re + double (spin q q ω) x y =
    1/2 - (corr ω x x).re - (corr ω y y).re + 2 * joint ω x y := by
  obtain ⟨hr,ha⟩ := holes (local_spin qu h) hn
  have hh : spin q q ω [(x,true),(y,true)] + spin q q ω [(x,true),(y,false)] +
      spin q q ω [(x,false),(y,true)] + spin q q ω [(x,false),(y,false)] =
      1 - 2 * corr ω x x - 2 * corr ω y y +
        4 * ω [(x,true),(x,false),(y,true),(y,false)] := by
    simp only [spin_half,Bool.not_true,Bool.not_false,show ∀ w : State, spin q q w [] = w [] from fun _ => rfl,
      prependWord,List.append_nil,List.cons_append,List.nil_append,h.valid.unit,corr]
    ring
  have hh' := congrArg Complex.re hh
  norm_num [Complex.mul_re,hr,ha] at hh'
  unfold corr double at hh'
  unfold corr double joint
  linarith only [hh']

end XY.Square.EasyAxis
