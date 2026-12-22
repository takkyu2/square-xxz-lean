module

public import XXZ.CrossSlope
public import XXZ.NearEnergy

/-!
# Passing the transverse wave estimate to the infinite lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.PairDrive

open Finset Matrix Selection Pulse.Iso

variable {t μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t 0 μ} {a : Series t 0 μ ω}
  {ψ v : Wave (Site L)} {I O : Type} [Fintype I] [Fintype O]

open Instrument Decay

theorem finite (hq : PureField q) (ht : 0 < t) (hh : q.h ≤ 1) (b : Bool)
    (i : I ↪ Cell) (j : O ↪ Cell) (hi : Function.Injective (project q.L ∘ i))
    (hj : Function.Injective (project q.L ∘ j)) (u : I → ℝ) (w : O → ℝ) :
    2*t*(amplitude q.state).re * (4*edgeSum (k q.state) b i j u w) ≤
      16*Near.magnitude t 0 μ * ∑ x, (u x)^2 + 2*t * ∑ y, (w y)^2 := by
  let p : I ↪ Site q.L := ⟨_,hi⟩
  let v := Instrument.mode W (spread p u) *ᵥ q.v
  have hv : (ev v q.H).re ≤ 16*Near.magnitude t 0 μ * ∑ x, (u x)^2 := by
    obtain ⟨E,he,hg⟩ := hq
    rw [he]
    simpa only [spread_square] using Near.bill hg (by rwa [abs_of_pos q.field]) (spread p u)
  have hx (z : Cell) : field q v z = ∑ x, u x * (4*k q.state (z-i x)) := by
    simp only [field,v,mode_spread,Matrix.sum_mulVec,Matrix.smul_mulVec,sum_br,smul_br,
      Complex.conj_ofReal,br_mul,(Ray.W_h _).eq,p,Function.Embedding.coeFn_mk,Function.comp_apply,
      uniform_eval q.uniform,Complex.re_sum,Complex.re_ofReal_mul,k,Box.state]
    apply sum_congr rfl
    intro x _
    ring
  have he := (dispersed hq ht v b j hj w).trans (add_le_add_left hv _)
  apply le_trans _ he
  apply le_of_eq
  congr 1
  simp only [hx,edgeSum,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem infinite (ha : ∀ i, PureField (a.p i)) (ht : 0 < t) (b : Bool)
    (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ) :
    2*t*(amplitude ω).re * (4*edgeSum (k ω) b i j u w) ≤
      16*Near.magnitude t 0 μ * ∑ x, (u x)^2 + 2*t * ∑ y, (w y)^2 := by
  have h1 := re_limit ((XY.continuous_amplitude.tendsto _).comp a.tends)
  have h2 : Tendsto (fun n => edgeSum (k (a.p n).state) b i j u w) atTop
      (𝓝 (edgeSum (k ω) b i j u w)) := tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    ((k_tend a _).sub (k_tend a _)).const_mul _
  apply le_of_tendsto ((h1.const_mul (2*t)).mul (h2.const_mul 4))
  filter_upwards [a.grows.eventually (project_eventually_injective i),
    a.grows.eventually (project_eventually_injective j),a.small.eventually (gt_mem_nhds zero_lt_one)]
    with n hi hj hh
  exact finite (ha n) ht ((a.p n).bound.trans (le_of_lt hh)) b i j hi hj u w

end XY.Square.PairDrive
