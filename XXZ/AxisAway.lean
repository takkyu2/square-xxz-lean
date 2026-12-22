module

public import XXZ.AxisCold
public import XXZ.FarWords

/-!
# No long-range checkerboard weight away from the isotropic center in the closed repulsive plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

variable {μ : ℝ}

theorem joint_far (ht : 0 < t) (hk : |K| ≤ 2*t) (ha : Agree t K μ)
    (hw : Minimizes t K μ ω) :
    Tendsto (joint ω 0) cofinite (𝓝 (rho ω ^ 2)) := by
  obtain ⟨η,hη,he,_⟩ := M_attained t K μ
  have hc := Pulse.Iso.top_clusters ht hk hη.1 he
  let w : Word Cell := [(0,true),(0,false)]
  have hf := hc w w
  have hq : η w = (rho ω : ℂ) := by
    rw [ha η ω hη.1 hw w rfl]
    exact real_n hw.1.1 0
  rw [hq,← pow_two,← Complex.ofReal_pow] at hf
  have hl := Complex.continuous_re.continuousAt.tendsto.comp hf
  simp only [Function.comp_def,Complex.ofReal_re] at hl
  apply hl.congr
  intro x
  simp only [w,relabel_cons,relabel_nil,add_zero,List.cons_append,List.nil_append]
  exact congrArg Complex.re (ha η ω hη.1 hw [(0,true),(0,false),(x,true),(x,false)] rfl)

theorem no_checker (h : TI ω) (hc : Tendsto (joint ω 0) cofinite (𝓝 r)) : bz ω = 0 := by
  let u := step true
  have hu : Tendsto (fun x : Cell => x+u) cofinite cofinite :=
    (show Function.Injective (fun x : Cell => x+u) from fun _ _ => add_right_cancel).tendsto_cofinite
  have hh : Tendsto (fun x => checker ω x + checker ω (x+u)) cofinite (𝓝 0) := by
    have hv := hc.sub (hc.comp hu)
    rw [sub_self] at hv
    have hn := hv.norm
    rw [norm_zero] at hn
    refine squeeze_zero_norm ?_ hn
    intro x
    simp only [checker,checker_formula h,stagger_zero,one_mul,stagger_add,u,stagger_step,
      Function.comp_apply]
    rw [show _ + _ = stagger x * (joint ω 0 x - joint ω 0 (x+step true)) by ring,
      norm_mul,Real.norm_eq_abs,stagger_abs,one_mul]
  have hb (x) : |checker ω x| ≤ 1 := (checker_bound h 0 x).trans (by norm_num)
  have ht := (checker_kernel h).limit hb
  rw [checker_weight h] at ht
  have hs := re_limit (sample_shift_step (fun x => (checker ω x : ℂ))
    (by intro x; simpa using hb x) true)
  simp only [Complex.sub_re,sample_re,Complex.ofReal_re,Complex.zero_re] at hs
  have he := re_limit (sample_converges (Complex.continuous_ofReal.continuousAt.tendsto.comp hh))
  simp only [Function.comp_def,sample_re,Complex.ofReal_re,sample_add] at he
  have hf := tendsto_nhds_unique he (ht.add (show Tendsto
    (fun L => sample L (fun x => checker ω (x+u))) atTop (𝓝 (0+bz ω)) from
      (hs.add ht).congr fun L => sub_add_cancel ..))
  linarith

theorem away_bz (ht : 0 < t) (hk : |K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t))
    (hw : Minimizes t K μ ω) : bz ω = 0 := by
  rcases hk with hk | ⟨rfl,hn⟩
  · exact no_checker hw.1 (joint_far ht hk.le (Selection.plane_agreement ht hk μ) hw)
  exact no_checker hw.1 (joint_far ht (abs_of_pos (by positivity : 0 < 2*t)).le
    (Pulse.Iso.field_agree ht hn) hw)

end XY.Square.EasyAxis
