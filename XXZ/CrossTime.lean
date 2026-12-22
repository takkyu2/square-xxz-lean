module

public import XXZ.CrossGradient

/-!
# Imaginary-time power law for XY spins at arbitrary density
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.PairDrive

open Finset Matrix Selection Pulse.Iso

variable {t μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t 0 μ} {a : Series t 0 μ ω}
  {ψ v : Wave (Site L)} {I O : Type} [Fintype I] [Fintype O]

open Decay

def toll (t μ : ℝ) := 2*(1+2*t)/(t*M t 0 μ)

theorem single (hq : PureField q) (ht : 0 < t) (hp : 0 < M t 0 μ)
    (ha : M t 0 μ/4 ≤ (amplitude q.state).re) :
    StepCost q (toll t μ) := by
  intro u hu x b
  let j : Unit ↪ Cell := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
  have he := dispersed hq ht u b j (fun _ _ _ => Subsingleton.elim ..) (fun _ => 1)
  simp only [Fintype.sum_unique,one_pow,one_mul,mul_one,j] at he
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ (show 0 < 2*t*(amplitude q.state).re by
    have : 0 < (amplitude q.state).re := by linarith
    positivity)
  refine he.trans ?_
  unfold toll
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos ht hp).le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ t*(1+2*t) by positivity)]

def prefactor (t μ : ℝ) := 4 + 4*Real.sqrt (budget t μ) + 2*toll t μ

theorem constant (ht : 0 < t) (hp : 0 < M t 0 μ) : 4 ≤ prefactor t μ := by
  unfold prefactor toll
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem time (ht : 0 < t) (hp : 0 < M t 0 μ) (hw : Minimizes t 0 μ ω)
    (hm : transverse ω = M t 0 μ) {F : Time.TableFlow} (hf : Euclidean t 0 μ ω F)
    (L : ℕ) (hs : (L+3:ℝ)^3 ≤ s) :
    Real.sqrt (L+3:ℝ) * ‖temporalW F s‖ ≤ prefactor t μ := by
  obtain ⟨a,ha,_⟩ := even_series ht (zone ht).bound hw hm
  have hz := time_tend ha (zone ht) hf ((by positivity : 0 ≤ (L+3:ℝ)^3).trans hs)
  have hy := re_limit ((XY.continuous_amplitude.tendsto _).comp a.tends)
  rw [Upper.max_value (show ω ∈ Upper.top t 0 μ from ⟨hw,hm⟩),Complex.ofReal_re] at hy
  have hq := hy.eventually (lt_mem_nhds (show M t 0 μ/4 < M t 0 μ/2 by linarith))
  have hl := le_of_tendsto_of_tendsto (hz.const_mul (2 * Real.sqrt (L+3:ℝ)))
    ((((square_tend a L).const_mul (4 * (L+3:ℝ))).const_add 1).add_const (4*toll t μ))
    (hq.mono fun i hi => path_time (ha i) (zone ht) (single (ha i) ht hp (le_of_lt hi))
      (by unfold toll; positivity) hs)
  unfold prefactor
  linarith only [hl,square ht hp hw hm L]

end XY.Square.PairDrive
