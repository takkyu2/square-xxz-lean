module

public import XXZ.CuspEndpoint

/-!
# A common local detector for minimizing states at and above an easy-axis reference coupling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

variable {r : ℝ}

def Aligned (t K : ℝ) (ω : State) :=
  Minimizes t K (2*K) ω ∧ (K = 2*t → Selected t ω)

structure Base (t K r : ℝ) : Prop where
  pos : 0 < t
  side : 2*t ≤ K
  low : 0 < r
  high : r ≤ 1
  size : ∀ ω, Aligned t K ω → 4 * bz ω = r^2

theorem base_axis (ht : 0 < t) (hk : 2*t < K)
    (hp : ∀ ω, Minimizes t K (2*K) ω → 0 < bz ω) :
    ∃ r, Base t K r := by
  obtain ⟨ω,hw⟩ := ti_exists t K (2*K)
  have h := hp _ hw
  refine ⟨Real.sqrt (4*bz ω),ht,hk.le,by positivity,?_,fun η hη => ?_⟩
  · rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith [(bz_range hw.1).2]⟩
  rw [Pulse.Axis.common ht hk hη.1 hw,Real.sq_sqrt (by positivity)]

theorem base_iso (ht : 0 < t) (hp : 0 < M t (2*t) (2*(2*t))) :
    Base t (2*t) (M t (2*t) (2*(2*t))) := by
  refine ⟨ht,le_rfl,hp,?_,fun ω hw => ?_⟩
  · obtain ⟨η,hη,hm,_⟩ := M_attained t (2*t) (2*(2*t))
    have h : Top t η := ⟨hη.1,hm⟩
    obtain ⟨u,v,hs,hc,hd⟩ := choose_angle (c:=0) (d:=1) (by norm_num)
    have hv := (rho_range (pure_turn (by decide : Even (1+3)) hs (top_point ht h 1)).min.1.1).2
    have hz := meridian_z hs h.1.1.1 0
    rw [hd,hc,(h.base ht).1,sz,stagger_zero,one_mul] at hz
    change rho (meridian u v η) - 1/2 = _ at hz
    unfold Neel.radius at hz
    linarith only [hv,hz]
  rw [order ht (hw.2 rfl)]
  ring

def detector (R : ℕ) (ω : State) := 4 * checkerWindow ω (square R)

theorem continuous_detector (R : ℕ) : Continuous (detector R) := by
  unfold detector checkerWindow checkerCorr joint corr
  fun_prop

theorem Base.localize (h : Base t K r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ ω, Aligned t K ω → |detector R ω - r^2| < ε := by
  have ht := h.pos
  have hk : 0 < K := lt_of_lt_of_le (by positivity) h.side
  have hu := (Instrument.cost_tends (3*Real.sqrt (4*t/K))).const_mul 4
  rw [mul_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds he)] with R hr
  intro ω hw
  rw [detector,← h.size ω hw,← mul_sub,abs_of_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (bz_window hw.1.1 (square R) univ_nonempty.map)))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Instrument.checker_error ht.le hk hw.1 R)
    (by norm_num)) hr

end XY.Square.Cusp
