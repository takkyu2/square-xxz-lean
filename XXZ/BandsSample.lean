module

public import XXZ.BandsWindow
public import XY.Continuum

/-!
# The folded two-sided grid and products of one-dimensional Riemann sums
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def trap (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ c, ∑ i ∈ range n, f (point n c i)) / (2*n)
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,add_div]
  map_smul' a f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum,mul_div_assoc]

def sample (n : ℕ) : (ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := trap n (fun x => trap n (f x))
  map_add' f g := by
    change trap n (fun x => trap n (f x + g x)) = _
    simp only [map_add]
    exact map_add (trap n) _ _
  map_smul' a f := by
    change trap n (fun x => trap n (a • f x)) = _
    simp only [map_smul]
    exact map_smul (trap n) _ _

theorem sample_sum (n : ℕ) (f : ℝ → ℝ → ℝ) :
    sample n f = area n (fun c d i j => f (point n c i) (point n d j))/(4*(n:ℝ)^2) := by
  simp only [sample,trap,LinearMap.coe_mk,AddHom.coe_mk,area,← sum_div,div_div]
  have he (c) : ∑ i ∈ range n, ∑ d, ∑ j ∈ range n, f (point n c i) (point n d j) =
      ∑ d, ∑ i ∈ range n, ∑ j ∈ range n, f (point n c i) (point n d j) := sum_comm
  simp only [he,show (2:ℝ)*n*(2*n)=4*n^2 by ring]

theorem sample_mono {f g : ℝ → ℝ → ℝ} (n : ℕ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ≤ g x y) :
    sample n f ≤ sample n g := by
  rw [sample_sum,sample_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun c _ => sum_le_sum fun d _ => sum_le_sum fun i hi =>
    sum_le_sum fun j hj => h _ (point_mem c (mem_range.mp hi)) _ (point_mem d (mem_range.mp hj))

theorem sample_tensor (n : ℕ) (f g : ℝ → ℝ) :
    sample n (fun x y => f x * g y) = trap n f * trap n g := by
  have he (x) : trap n (fun y => f x * g y) = f x * trap n g := map_smul (trap n) (f x) g
  change trap n (fun x => trap n (fun y => f x * g y)) = _
  simp only [he]
  simp only [trap,LinearMap.coe_mk,AddHom.coe_mk,← sum_mul]
  ring

def integral01 (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

theorem trap_limit (hf : Continuous f) : Tendsto (fun n => trap n f) atTop (𝓝 (integral01 f)) := by
  have hl : Tendsto (fun n => grid n f) atTop (𝓝 (integral01 f)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).uniformContinuousOn_of_continuous hf.continuousOn)
      (ε/2) (half_pos hε)
    have hv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hv.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with n hn hpos
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact grid_approx hpos hf fun x hx y hy hi => by
      rw [← Real.dist_eq]; exact (hd x hx y hy (hi.trans_lt hn)).le
  have hu : Tendsto (fun n : ℕ => ((f 1-f 0)/2)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp := hl.add hu
  rw [add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := sum_range_sub (fun i => f ((i:ℝ)/n)) n
  rw [sum_sub_distrib,div_self (by positivity : (n:ℝ) ≠ 0),Nat.cast_zero,zero_div] at he
  simp only [trap,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_bool,point,node,ite_true,
    Bool.false_eq_true,ite_false,grid]
  field_simp
  linarith only [he]

theorem sample_tensor_limit (hf : Continuous f) (hg : Continuous g) :
    Tendsto (fun n => sample n (fun x y => f x * g y)) atTop (𝓝 (integral01 f * integral01 g)) := by
  simp only [sample_tensor]
  exact (trap_limit hf).mul (trap_limit hg)

end XY.Square.Bands
