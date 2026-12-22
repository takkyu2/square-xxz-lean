module

public import XXZ.AxisSign

/-!
# Opposite sublattices force the transverse component to vanish
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

theorem change_ergodic (h : ErgodicTable (stride 1) ω) : ErgodicTable (stride 1) (change ω) := by
  have hr : ErgodicTable (stride 1) (spin q q ω) := by
    have hu : q^2+(-q)^2=1 := by simpa using qu
    refine ⟨spin_period qu h.1,?_⟩
    intro u v hm hn he
    have hf := spin_mid q (-q) he
    rw [reverse_spin qu h.1.1] at hf
    have ha := congrArg (spin q (- -q))
      (h.2 _ _ (spin_period hu hm) (spin_period hu hn) hf)
    rwa [reverse_spin hu hm.1,reverse_spin hu hn.1] at ha
  refine hr.rotate sign_unit ?_
  intro x i
  change signAt ((1+3) • x + i) = signAt i
  rw [signAt,stagger_add,even_sign Pulse.Axis.four,one_mul]
  rfl

theorem same_ray (h : ErgodicTable (stride 1) ω)
    (hb : Best t K s (cellMean 1 ω)) (ht : 0 < t) (hs : 0 ≤ s) (x y : Cell) :
    ‖conj (ω [(x,false)]) * ω [(y,false)]‖ = (conj (ω [(x,false)]) * ω [(y,false)]).re := by
  have hh := h.cluster [(x,true)] [(y,false)]
  have ha : ω [(x,true)] = conj (ω [(x,false)]) := h.1.1.conj [(x,false)]
  rw [ha] at hh
  apply le_antisymm _ (Complex.re_le_norm _)
  apply le_of_tendsto_of_tendsto hh.norm (re_limit hh)
  refine Eventually.of_forall fun i => ?_
  simp only [sample_re]
  refine (norm_sample i _).trans (sample_le _ fun z => ?_)
  exact (best_sign h.1 hb ht hs _ (by rfl)).le

theorem flip_im {a b c : ℝ} (h :
    ‖conj ((a:ℂ)+Complex.I*c) * (-1 * ((b:ℂ)+Complex.I*c))‖ =
    (conj ((a:ℂ)+Complex.I*c) * (-1 * ((b:ℂ)+Complex.I*c))).re) : c = 0 := by
  have he := congrArg Complex.im (on_real h)
  have hr := h ▸ (norm_nonneg (conj ((a:ℂ)+Complex.I*c) * (-1 * ((b:ℂ)+Complex.I*c))))
  simp [Complex.mul_re,Complex.mul_im] at he hr
  by_contra hc
  have hab : a = b := by
    apply mul_right_cancel₀ hc
    linarith only [he]
  subst b
  nlinarith [sq_pos_of_ne_zero hc]

theorem pure_im (ht : 0 < t) (hk : 2*t < K) (h : Pure t K (2*K) 1 ω) :
    (amplitude ω).im = 0 := by
  have hp : 0 ≤ K := by linarith
  have he := same_ray (change_ergodic h.ergodic) (best h.min)
    (show 0 < normal t K by unfold normal; linarith)
    (show 0 ≤ anomalous t K by unfold anomalous; linarith) 0 (step false)
  rw [onsite h.min.1.1,onsite h.min.1.1,h.constant_b ht hp,h.constant_b ht hp,signAt,signAt,
    stagger_zero,stagger_step,Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_one,one_mul] at he
  exact flip_im he

theorem pure_zero (ht : 0 < t) (hk : 2*t < K) (h : Pure t K (2*K) 1 ω) :
    amplitude ω = 0 := by
  have hy := pure_im ht hk h
  have hx := pure_im ht hk (pure_phase Complex.norm_I h)
  rw [phase_amplitude,Complex.I_mul_im] at hx
  exact Complex.ext hx hy

end XY.Square.EasyAxis
