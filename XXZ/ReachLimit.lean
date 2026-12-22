module

public import XXZ.ReachCap

/-!
# Uniform strict improvement of finite tests near one clustered reference point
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

structure Space (D : ℝ) (N : ℕ) (q : Box t K μ) : Prop where
  pars : Range D t K μ
  pure : PureField q
  bound : q.h ≤ 1
  floor : 1 ≤ 2^N*q.h
  room : 2 * pad N ≤ q.L

theorem Space.data (h : Space D N q) (hg : q.state ∈ gate δ C (pad N)) :
    Data D δ N q := ⟨h.pars,h.pure,h.bound,hg.1,h.floor,h.room⟩

theorem Space.length (h : Space D N q) : pad N ≤ q.L := by have := h.room; omega

def Maximal (p : Parameters) (ω : State) := ω ∈ Upper.top p.1 p.2.1 p.2.2

theorem Maximal.unique (hp : Side p) (h : Maximal p ω) (h' : Maximal p η) : ω = η :=
  Upper.maximizer_unique hp.1.pos hp.1.bound h h'

theorem maximal_exists (p : Parameters) : ∃ ω, Maximal p ω := by
  obtain ⟨ω,hw,hm,_⟩ := M_attained p.1 p.2.1 p.2.2
  exact ⟨ω,hw.1,hm⟩

theorem gate_limit {z : ℕ → Parameters} {q : ∀ i, Family (z i)} {w : ℕ → ℕ}
    (hp : Side p) (hd : 0 < δ) (hz : Tendsto z atTop (𝓝 p))
    (hs : Tendsto (fun i => (q i).h) atTop (𝓝 0)) (hw : Tendsto w atTop atTop)
    (hf : ∀ i, Space D (w i) (q i)) (hg : ∀ i, (q i).state ∈ gate δ C (pad (w i)))
    (he : Tendsto (fun i => (q i).state) atTop (𝓝 ω)) :
    Maximal p ω ∧ Stable ω ∧ Tail C ω ∧ 8*δ ≤ (amplitude ω).re := by
  have hl := pad_large.comp hw
  have hv := box_limit hz (tendsto_atTop_mono (fun i => (hf i).length) hl) hs
    (fun i => (hf i).pure) he
  have ha := stable_limit he (fun i => stable_box (hf i).pure (hf i).pars.zone)
  have hc := limit_cap he hl (fun i => (hg i).2)
  have hm : 8*δ ≤ (amplitude ω).re := ge_of_tendsto' (amplitude_limit he) (fun i => (hg i).1)
  exact ⟨⟨hv,ha.top hp hv (by linarith) hc⟩,ha,hc,hm⟩

theorem to_maximal {z : ℕ → Parameters} {q : ∀ i, Family (z i)} {w : ℕ → ℕ}
    (hp : Side p) (hd : 0 < δ) (hz : Tendsto z atTop (𝓝 p))
    (hs : Tendsto (fun i => (q i).h) atTop (𝓝 0)) (hw : Tendsto w atTop atTop)
    (hf : ∀ i, Space D (w i) (q i)) (hg : ∀ i, (q i).state ∈ gate δ C (pad (w i)))
    (hω : Maximal p ω) : Tendsto (fun i => (q i).state) atTop (𝓝 ω) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨η,_,v,hv,he⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => (q (u n)).state) (fun n => mem_bounded.mpr (inBox_bound (q (u n)).unit))
  have h := hu.comp hv.tendsto_atTop
  have hm := (gate_limit (q:=fun i => q (u (v i))) hp hd (hz.comp h) (hs.comp h)
    (hw.comp h) (fun i => hf _) (fun i => hg _) he).1
  rw [Maximal.unique hp hω hm]
  exact ⟨v,he⟩

def stepSize (n : ℕ) := 1/((n:ℝ)+1)

theorem stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem margin (D : ℝ) (hp : Side p) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C)
    (hω : Maximal p ω) (ha : 16*δ < (amplitude ω).re) (ht : Tail (C/4) ω) :
    ∃ k : ℕ, ∀ {z : Parameters}, dist z p < stepSize k →
      ∀ {N} {q : Family z}, Space D N q → k ≤ N → q.h ≤ stepSize k →
        q.state ∈ gate δ C (pad N) → q.state ∈ gate (2*δ) (C/2) (pad N) := by
  by_contra! hn
  choose z hz w q hf hw hs hg hm using hn
  have h₁ : Tendsto z atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun i => dist_nonneg) (fun i => (hz i).le) stepSize_zero)
  have h₂ : Tendsto (fun i => (q i).h) atTop (𝓝 0) :=
    squeeze_zero (fun i => (q i).field.le) hs stepSize_zero
  have he := to_maximal (q:=q) hp hd h₁ h₂ (tendsto_atTop_mono hw tendsto_id) hf hg hω
  obtain ⟨n,hl⟩ := eventually_atTop.1 (large D hd hd' hc)
  have hb : Cap (C/4) (2^n) ω := fun j hj x hx _ => ht j hj x hx
  obtain ⟨i,hi,hi'⟩ := ((amplitude_limit he).eventually (lt_mem_nhds ha) |>.and
    (finite_limit he hb (show C/4 < C/2 by linarith))).exists
  exact hm i ⟨by linarith only [show 16*δ < (amplitude (q i).state).re from hi],
    close_tail (by linarith) hi' (fun j hj => hl j hj ((hf i).data (hg i))
      (patch_iff.mpr (hg i)))⟩

end XY.Square.Reach
