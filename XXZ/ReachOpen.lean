module

public import XXZ.ReachStart

/-!
# Propagation of the finite-box estimates into a three-parameter neighborhood
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

theorem stepSize_anti : Antitone stepSize := by
  intro i j hij
  unfold stepSize
  gcongr

theorem extend (hp : Side p) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C)
    (hm : 32*δ < magnetization p) (hf : Starts D δ (C/4) p)
    (ha : 0 < a) (hr : ∀ z ∈ area p a, Range D z.1 z.2.1 z.2.2) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ area p b, Starts D δ C z := by
  obtain ⟨ω,hω⟩ := maximal_exists p
  have ht := (hf.limit hp hd hω).2.1
  have hmag : 16*δ < (amplitude ω).re := by
    rw [magnetization,← hω.2,transverse_eq hω.1.1.1] at hm
    linarith
  obtain ⟨k,hk⟩ := margin D hp hd hd' hc hω hmag ht
  let b := min a (stepSize k)
  have hb : 0 < b := lt_min ha (stepSize_pos k)
  have hv (z : area p b) : Range D z.val.1 z.val.2.1 z.val.2.2 :=
    hr _ ⟨Metric.ball_subset_ball (min_le_left ..) z.property.1,z.property.2⟩
  refine ⟨b,hb,?_⟩
  intro z hz i
  obtain ⟨N,hN,q,hq,hh,_,hg⟩ := hf (max i k)
  have hq' (z : area p b) : Space D N (snapshot z.property.2 q.field q.L) :=
    ⟨hv z,clean ..,hq.bound,hq.floor,hq.room⟩
  have hl : q.state ∈ gate δ C (pad N) :=
    ⟨hg.1,fun j hj x hx hm => (hg.2 j hj x hx hm).trans (width_mono hj (by linarith))⟩
  have hi := propagate hp hb hd (zero_lt_one.trans_le hc) hq.pure hl
    (fun z => hk (z:=z.val) ((Metric.mem_ball.mp z.property.1).trans_le (min_le_right ..))
      (hq' z) (by omega) (hh.trans (stepSize_anti (le_max_right ..))))
  exact ⟨N,by omega,_,hq' ⟨z,hz⟩,hh.trans (stepSize_anti (le_max_left ..)),rfl,hi ⟨z,hz⟩⟩

theorem neighborhood (hp : Seed.Slice t K μ) (hm : 0 < M t K μ) :
    ∃ (D δ C a : ℝ), 1 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ C ∧ 0 < a ∧
      ∀ z ∈ area (t,K,μ) a, Starts D δ C z := by
  have hs : Side (t,K,μ) := by
    refine ⟨hp.1,?_⟩
    change -(2*t) < K
    have := hp.1.pos
    rcases hp.2 with he|he
    · linarith
    linarith [he.1]
  obtain ⟨D,a,hD,ha,hr⟩ := local_range hs
  let δ := min 1 (M t K μ / 64)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left ..
  have hv : 32*δ < M t K μ := by linarith [show δ ≤ M t K μ/64 from min_le_right ..]
  obtain ⟨C,hc,hf⟩ := start (hr _ (in_area hs ha)) hp hd hv
  have hh : 1 ≤ 4*C := by linarith
  obtain ⟨b,hb,he⟩ := extend hs hd hd' hh hv (by rw [show 4*C/4 = C by ring]; exact hf) ha hr
  exact ⟨D,δ,4*C,b,hD,hd,hd',hh,hb,he⟩

end XY.Square.Reach
