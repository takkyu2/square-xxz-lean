module

public import XXZ.NearWeights
public import XXZ.NearFilter
public import XXZ.DecayTime

/-!
# From heat decay to equal-time decay without a lower spectral gap
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso NormedSpace
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X} {ψ : Wave (Site L)}

variable {N : ℝ} {P : Time.TableFlow}

theorem finite_bridge (hg : FieldGround t K μ h E L ψ) (hh : |h| ≤ 1)
    (hu : UniformWave ψ) (hN : 1 ≤ N) (hd : speed t K μ*N^3 + N ≤ n)
    {x y : Site L} (hf : Far y n x) :
    |(ev ψ (W x * W y)).re| ≤ (361 + 16*magnitude t K μ)/N +
      6 * (ev ψ (W 0 * Upper.kernel (gapOp t K μ h E L) N * W 0)).re := by
  let H := gap_hermitian t K μ h E L
  let u (x : Site L) := W x *ᵥ ψ
  let p := weights H (u x) (u y)
  have hm (x : Site L) : mass (u x) = 1 := by
    rw [show u x = W x *ᵥ ψ from rfl,W,← Upper.skew_eq,smul_mulVec,mass_smul,
      Upper.skew_mass,hg.unit,Complex.norm_I]
    norm_num
  have hp : ∑ i, p i = 1 := by
    simp only [p,weights,← sum_div,sum_add_distrib,← mass_modes H,hm]
    norm_num
  have hs (r : ℝ) (hr : r ∈ Set.Icc 0 (N^3)) :
      |∑ i, cross H (u x) (u y) i * Real.sin (r*H.eigenvalues i)| ≤ Real.exp (-N) := by
    apply (cone_sum hg hh hf r hr.1).trans
    rw [Real.exp_le_exp]
    linarith only [hd,mul_le_mul_of_nonneg_left hr.2 (velocity t K μ).le]
  have h₁ : ∑ i, p i * H.eigenvalues i ≤ 16*magnitude t K μ := by
    simp only [p,weights,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      rw [mul_two]; exact add_le_add (cost hg hh x) (cost hg hh y))
  have h₂ : ∑ i, p i * Real.exp (-N*H.eigenvalues i) =
      (ev ψ (W 0 * Upper.kernel (gapOp t K μ h E L) N * W 0)).re := by
    simp only [p,weights,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
    rw [← heat hu t K μ h E N x]
    have h₃ := (heat hu t K μ h E N y).trans (heat hu t K μ h E N x).symm
    unfold u H
    rw [h₃]
    ring
  have hv := extract hp (domination H (u x) (u y)) hg.nonneg hN hs
  rw [cross_sum,h₂] at hv
  unfold u at hv
  rw [br_adj,(Ray.W_h _).eq,mulVec_mulVec,br_ev] at hv
  exact hv.trans (add_le_add_left (div_le_div_of_nonneg_right
    (add_le_add_right h₁ _) (by linarith)) _)

open Decay

theorem bridge (hr : Zone t K) (hw : Minimizes t K μ ω)
    (hm : transverse ω = M t K μ) (hp : Euclidean t K μ ω P)
    (hN : 1 ≤ N) (x : Cell) (hd : speed t K μ*N^3 + N + 1 ≤ ‖x‖) :
    ‖spatialW ω x‖ ≤ (361 + 16*magnitude t K μ)/N + 6 * ‖temporalW P N‖ := by
  obtain ⟨a,ha,_⟩ := even_series hr.pos hr.bound hw hm
  let n := ⌊‖x‖⌋₊
  have hn : speed t K μ*N^3 + N ≤ (n:ℝ) := by
    unfold n
    linarith only [hd,Nat.lt_floor_add_one ‖x‖]
  have hf := a.grows.eventually (far_limit x (Nat.floor_le (norm_nonneg _)))
  have hs := a.small.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have ht := time_tend ha hr hp (show 0 ≤ N by linarith)
  rw [k_norm ha hr, k]
  rw [show 4*((spatialW ω x).re/4) = (spatialW ω x).re by ring]
  apply le_of_tendsto_of_tendsto (re_limit (tend a x))
    ((ht.const_mul 6).const_add ((361+16*magnitude t K μ)/N))
  filter_upwards [hf,hs] with i hi hε
  let b := a.p i
  obtain ⟨E,he,hg⟩ := ha i
  have hh : |b.h| ≤ 1 := by rw [abs_of_pos b.field]; exact b.bound.trans (le_of_lt hε)
  have hy := uniform_eval b.uniform 0 x
  rw [sub_zero,project_zero] at hy
  have ht' := finite_bridge hg hh b.uniform hN hn hi
  change (spatialW (inBox b.L b.v) x).re ≤ _ + 6 * field b (hot b N) 0
  rw [← hy,field,project_zero,hot_value]
  apply (le_abs_self _).trans
  rw [he]
  exact ht'

end XY.Square.Near
