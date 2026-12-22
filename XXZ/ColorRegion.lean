module

public import XXZ.Base
public import XXZ.PivotOpen
public import XXZ.RebateOrder
public import XXZ.ColorThermo

/-!
# Joining the open easy-plane region to the quantitative center estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace XY.Square.Dots.Prism.Curves

theorem repulsive (h : Secured false 445 1000) :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → 1/1000 ≤ (M t K (2*K))^2/4 ∧
    (∀ ω, Minimizes t K (2*K) ω → 1/1000 ≤ condensate ω) ∧
    ∀ k, Optical t K (2*K) k (drude t K (2*K) k) ∧ t/1000 ≤ drude t K (2*K) k := by
  intro t K ht hk hu
  obtain ⟨ω,hw⟩ := ti_exists t K (2*K)
  have ha := Pulse.center_agreement ht hk hu
  have hm : 1/1000 ≤ (M t K (2*K))^2/4 := by
    rcases le_total (100*K) (89*t) with hl|hl
    · exact (Rebate.small ht hk hl).1.le
    rw [← ha.M_sq hw]
    have hj : 0 < J t := by unfold J; positivity
    apply plane_lower h ht (by linarith) hu _ _ hw
    · apply (le_div_iff₀ hj).mpr
      norm_num [unit,J]
      linarith
    norm_num [unit]
    exact (div_le_one hj).mpr hu.le
  refine ⟨hm,fun _ hη => by rwa [ha.M_sq hη],fun k => ?_⟩
  obtain ⟨D,hD,hb,_⟩ := center_weight ht hk hu hw
  rw [(hD k).drude_eq]
  exact ⟨hD k,by linarith only [hb,mul_le_mul_of_nonneg_left hm ht.le]⟩

theorem region (h : Secured false 445 1000) (s : Atlas.Invoice) :
    IsOpen ordered ∧
    (∀ z ∈ ordered, ∀ k, Optical z.1 z.2.1 z.2.2 k (drude z.1 z.2.1 z.2.2 k) ∧ 0 < drude z.1 z.2.1 z.2.2 k) ∧
    (∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → ∃ r : ℝ, 0 < r ∧ ∀ K : ℝ, |K| < r → (t,K,μ) ∈ ordered) ∧
    (∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → (t,K,2*K) ∈ ordered) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t K μ, 0 < t → 1-ε < delta t K → delta t K < 1 → |u t K μ| < ε → (t,K,μ) ∈ ordered := by
  refine ⟨Pivot.open_order,?_,?_,?_,?_⟩
  · rintro ⟨t,K,μ⟩ ⟨⟨ht,hk⟩,hm⟩ k
    obtain ⟨ω,hw⟩ := ti_exists t K μ
    have hw' := (Ripple.positive (t:=t) (K:=K) (μ:=μ) ⟨⟨ht,Or.inl hk⟩,hm⟩).2 ω hw k
    exact ⟨(hw'.1 _).mpr rfl,hw'.2.1⟩
  · intro t μ ht hμ
    have hx : (t,0,μ) ∈ ordered :=
      ⟨⟨ht,by change |(0:ℝ)| < 2*t; rw [abs_zero]; positivity⟩,zero_order ht hμ⟩
    have hf : Continuous (fun K : ℝ => (t,K,μ)) := by fun_prop
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (Pivot.open_order.preimage hf) (0:ℝ) hx
    exact ⟨r,hr,fun K hk => hs (by simpa [Metric.mem_ball,Real.dist_eq] using hk)⟩
  · intro t K ht hk hu
    have hm := (repulsive h t K ht hk hu).1
    refine ⟨⟨ht,show |K| < 2*t by rwa [abs_of_nonneg hk]⟩,?_⟩
    change 0 < M t K (2*K)
    exact lt_of_le_of_ne (M_nonneg ..) (fun he => by rw [← he] at hm; norm_num at hm)
  obtain ⟨ε,he,hu,hl,_⟩ := s.around
  refine ⟨ε,he,?_⟩
  intro t K μ ht h1 h2 h3
  have hj : 0 < J t := by unfold J; positivity
  have hK : K < 2*t := (div_lt_one hj).mp h2
  have hp : 0 < K := (div_pos_iff_of_pos_right hj).mp (show 0 < delta t K by linarith)
  have hm := (hl t K μ ht h1 h2.le h3 (Or.inl hK.ne)).1
  exact ⟨⟨ht,show |K| < 2*t by rwa [abs_of_pos hp]⟩,show 0 < M t K μ by linarith⟩

end XY.Square.Dots.Prism.Curves
