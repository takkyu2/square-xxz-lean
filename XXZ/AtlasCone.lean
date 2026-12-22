module

public import XXZ.AtlasEnergy
public import XXZ.PivotBoundary
public import XXZ.RipplePositive
public import XXZ.TiltWidth

/-!
# Uniform easy-plane and longitudinal neighborhoods in exchange units
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open EasyAxis

variable {t K μ d ε : ℝ} {ω : State}

theorem minimize_units (ht : 0 < t) (K μ : ℝ) :
    Minimizes t K μ = Minimizes (1/2) (delta t K) (μ / J t) := by
  have hp : 0 < J t := by unfold J; positivity
  have h (ω : State) : densityEnergy t K μ ω =
      J t * densityEnergy (1/2) (delta t K) (μ / J t) ω := by
    unfold densityEnergy delta J
    field_simp
  funext ω
  apply propext
  simp only [Minimizes,h,mul_le_mul_iff_right₀ hp]

theorem M_units (ht : 0 < t) (K μ : ℝ) :
    M t K μ = M (1/2) (delta t K) (μ/J t) := by
  rw [M,M,minimize_units ht]

theorem Invoice.magnet (h : Invoice) (ht : 0 < t) : 9/50 ≤ M t (2*t) (4*t) := by
  nlinarith only [M_nonneg t (2*t) (4*t),h.neel ht]

theorem Invoice.left (h : Invoice) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ t K μ, 0 < t → 1-ε < delta t K → delta t K ≤ 1 →
      |u t K μ| < ε → 4/25 < M t K μ := by
  have hv : 9/50 ≤ M (1/2) 1 2 := by convert h.magnet (t:=1/2) (by norm_num) using 1; norm_num
  have hc := Pivot.continuous_region ((1/2),1,2) (by norm_num [Pivot.region])
  obtain ⟨a,ha,hp⟩ := Metric.continuousWithinAt_iff.mp hc (1/50) (by norm_num)
  let s := min (1/2) (a/4)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/2 := min_le_left ..
  refine ⟨s,hs,hs',?_⟩
  intro t K μ ht hd hu hm
  have hk : 0 < delta t K := by linarith
  have ha' : s ≤ a/4 := min_le_right ..
  have hm' : μ/J t = u t K μ + 2*delta t K := by
    unfold u delta
    ring
  have he : dist ((1/2,delta t K,μ/J t):Parameters) (1/2,1,2) < a := by
    simp only [Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq,abs_lt]
    rw [abs_lt] at hm
    exact ⟨ha,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  have hh := hp (show ((1/2,delta t K,μ/J t):Parameters) ∈ Pivot.region from
    ⟨by norm_num,by change -(2*(1/2)) < delta t K; linarith,
      by change delta t K ≤ 2*(1/2); linarith⟩) he
  simp only [magnetization,Real.dist_eq,abs_lt] at hh
  rw [M_units ht]
  linarith only [hv,hh.1]

theorem Invoice.right (h : Invoice) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t K, 0 < t → 1 < delta t K → delta t K < 1+ε →
      ∀ ω, Minimizes t K (2*K) ω → 1/200 < bz ω := by
  choose v hv using fun p : ℝ × ℝ => ti_exists p.1 p.2 (2*p.2)
  have hc := EasyAxis.continuous v hv (1/2,1) (by norm_num)
  have hx : 81/10000 ≤ intensity (v (1/2,1)) := by
    rw [from_left (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num) (hv (1/2,1))]
    convert h.neel (t:=1/2) (by norm_num) using 1; norm_num
  obtain ⟨a,ha,hp⟩ := Metric.continuousWithinAt_iff.mp hc (3/1000) (by norm_num)
  refine ⟨a,ha,?_⟩
  intro t K ht hk hu ω hw
  have he : dist ((1/2,delta t K):ℝ × ℝ) (1/2,1) < a := by
    simp only [Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq,abs_lt]
    exact ⟨ha,by linarith,by linarith⟩
  have hh := hp (show 0 < ((1/2,delta t K):ℝ × ℝ).1 ∧ 0 ≤ delta t K from
    ⟨by norm_num,by linarith⟩) he
  rw [Real.dist_eq,abs_lt] at hh
  have ht' : (0:ℝ) < 1/2 := by norm_num
  have hd : 0 ≤ delta t K := by linarith
  have hh' := unique ht' hd (hv (1/2,delta t K)) (Bands.in_units ht hw)
  rw [show intensity ω = condensate ω + bz ω from rfl,no_bec ht' (by change 2*(1/2) < delta t K; linarith) (Bands.in_units ht hw),
    zero_add] at hh'
  linarith only [hx,hh.1,hh']

end XY.Square.Dots.Atlas
