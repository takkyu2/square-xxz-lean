module

public import XXZ.DecayW
public import XXZ.FarWords
public import XXZ.Infrared

/-!
# No constant component in the orthogonal spin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


theorem gram (hw : TI ω) : Gram.IsKernel (k ω) := by
  rw [k_eq]
  exact Instrument.kernel_pos false (hw.stationary.rotate (q := fun _ => Complex.I) (fun _ => Complex.norm_I) (by intros; rfl))

theorem flip (hw : TI ω) (x : Cell) : k ω (-x) = k ω x := by
  let j (z : Cell) : Unit ↪ Cell := ⟨fun _ => z,fun _ _ _ => Subsingleton.elim ..⟩
  have he := Instrument.cross_flip (gram hw) (j 0) (j x)
  simp only [Gram.cross,Fintype.sum_unique] at he
  change k ω (0-x) = k ω (x-0) at he
  simpa using he

theorem tends_zero (hr : Zone t K) (hw : Minimizes t K μ ω)
    (hm : transverse ω = M t K μ) : Tendsto (k ω) cofinite (𝓝 0) := by
  have hf := top_clusters hr.pos hr.bound hw hm
  have hc := Upper.max_value (show ω ∈ Upper.top t K μ from ⟨hw,hm⟩)
  have hl (u v : Bool) : Tendsto (fun x => ω [(0,u),(x,v)]) cofinite
      (𝓝 (ω [(0,u)] * ω [(0,v)])) := by
    simpa using hf [(0,u)] [(0,v)]
  have he := (Complex.continuous_re.continuousAt.tendsto.comp ((((hl false true).add (hl true false)).sub (hl false false)).sub
    (hl true true))).div_const 4
  rw [creation_amplitude hw.1.1,hc,Complex.conj_ofReal] at he
  simp only [amplitude] at hc
  rw [hc] at he
  simp only [add_sub_cancel_right,sub_self,Complex.zero_re,zero_div] at he
  exact he

theorem gradient (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω) :
    Instrument.Bound (k ω) (Instrument.strength false t K / (4*Instrument.weight false t K)) := by
  rw [k_eq]
  exact Instrument.bound false hr.pos.le hk (hw.phase Complex.norm_I) (show 0 < 2*t by linarith [hr.pos])

theorem weight_zero (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) : Gram.weight (k ω) = 0 :=
  tendsto_nhds_unique (Instrument.Bound.limit (gradient hr hk hw) (gram hw.1)) (tends_zero hr hw hm)

end XY.Square.Decay
