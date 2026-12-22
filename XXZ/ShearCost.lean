module

public import XXZ.ShearAction
public import XXZ.ShearDeriv

/-!
# The diagonal curvature is paid for by a sum of transverse pair correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X}

theorem comm_bound (hu : mass u = 1) (T : Finset X) :
    (ev u (adOp (lowering T)ᴴ (lowering T))).re ≤ T.card := by
  have he (i : X) (hi : i ∈ T) :
      adOp (ladder i true) (lowering T) = adOp (ladder i true) (ladder i false) := by
    rw [lowering,ad_sum]
    exact sum_eq_single_of_mem _ hi (by
      intro j _ hj
      rw [adOp,ladder_commute hj.symm,sub_self])
  rw [show (lowering T)ᴴ = ∑ i ∈ T, ladder i true by
    simp only [lowering,conjTranspose_sum,ladder_adj,Bool.not_false]]
  rw [sum_ad,ev_sum,Complex.re_sum]
  apply le_trans (b:=∑ _i ∈ T, (1:ℝ)) _ (by simp)
  refine sum_le_sum fun i hi => ?_
  rw [he i hi,adOp,ev_sub,Complex.sub_re]
  have hp := ev_square u (ladder i true)
  rw [ladder_adj] at hp
  have hv := congrArg Complex.re (congrArg (ev u) (anti_commute i))
  rw [ev_add,ev_one,hu,Complex.add_re,Complex.ofReal_one,Complex.one_re] at hv
  have hq := congrArg Complex.re hp
  rw [Complex.ofReal_re,Bool.not_true] at hq
  unfold hop at hv
  linarith only [hv,hq,mass_nonneg (ladder i true *ᵥ u)]

theorem sum_corr (hr : Plain u) (T : Finset X) :
    mass ((lowering T - (lowering T)ᴴ) *ᵥ u) =
      ∑ i ∈ T, ∑ j ∈ T, corrY u 1 i j := by
  have he : lowering T - (lowering T)ᴴ = ∑ i ∈ T, skew i := by
    simp only [lowering,conjTranspose_sum,ladder_adj,Bool.not_false,skew_eq,sum_sub_distrib]
  rw [he,← Complex.ofReal_re (mass _),← ev_square]
  simp only [conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,ev_sum,Complex.re_sum,
    skew_corr hr,one_mulVec,br_mul]
  exact sum_comm

theorem cost (hv : Plain u) (hu : mass u = 1) (T : Finset X) :
    -(curvature (test u T)).re ≤ T.card + ∑ i ∈ T, ∑ j ∈ T, corrY u 1 i j := by
  let L := lowering T
  have he : -Lᴴ * -Lᴴ + -Lᴴ * L + (-Lᴴ * L + L * L) =
      0 - (adOp Lᴴ L + (L-Lᴴ)ᴴ * (L-Lᴴ)) := by
    rw [adOp,conjTranspose_sub,conjTranspose_conjTranspose]
    noncomm_ring
  change -(curvature (two_exp u (-Lᴴ) L)).re ≤ _
  rw [second_exp,he,ev_sub,ev_add,ev_square,show ev u 0 = 0 by simp [ev],Complex.sub_re,Complex.zero_re,
    Complex.add_re,Complex.ofReal_re,zero_sub,neg_neg,← sum_corr hv]
  exact add_le_add_left (comm_bound hu T) _

theorem upper (h : StableTable (pureMoments u)) (hv : Plain u) (hu : mass u = 1)
    (hm : ∀ i ∈ T, a ≤ (ev u (ladder i false)).re) (ha : 0 < a)
    (hc : ∀ i ∈ T, ∑ j ∈ T, corrY u 1 i j ≤ 2) :
    mass (run T u (β*(a/12:ℝ))) ≤ Real.exp (-(a*T.card)*(a/12)) := by
  have ht : ∑ i ∈ T, ∑ j ∈ T, corrY u 1 i j ≤ T.card*2 := by
    simpa using sum_le_sum hc
  refine norm_upper h hv (b := 3*T.card) ((cost hv hu T).trans (by linarith)) (by positivity)
    (by positivity) ?_ (left_exp ..) (right_exp ..)
  rw [order]
  have hs := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hs
  linarith only [hs]

end XY.Square.Shear
