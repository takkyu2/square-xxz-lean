module

public import XXZ.ReachField

/-!
# Arbitrarily large test boxes at any ordered reference point of the two slices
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

def Starts (D δ C : ℝ) (p : Parameters) :=
  ∀ i : ℕ, ∃ N, i ≤ N ∧ ∃ q : Family p, Space D N q ∧ q.h ≤ stepSize i ∧
    q.ε = q.h ∧ q.state ∈ gate δ C (pad N)

theorem Starts.limit (hf : Starts D δ C p) (hp : Side p) (hd : 0 < δ)
    (hω : Maximal p ω) :
    Stable ω ∧ Tail C ω ∧ 8*δ ≤ (amplitude ω).re := by
  choose w hw q ha hb _ hg using hf
  have ht : Tendsto (fun i => (q i).h) atTop (𝓝 0) :=
    squeeze_zero (fun i => (q i).field.le) hb stepSize_zero
  have hl := tendsto_atTop_mono hw tendsto_id
  have he := to_maximal (z:=fun _ => p) (q:=q) hp hd tendsto_const_nhds ht hl ha hg hω
  exact (gate_limit (z:=fun _ => p) (q:=q) hp hd tendsto_const_nhds ht hl ha hg he).2

theorem Starts.pos (hf : Starts D δ C p) (hp : Side p) (hd : 0 < δ) :
    16*δ ≤ magnetization p := by
  obtain ⟨ω,hω⟩ := maximal_exists p
  have he := (hf.limit hp hd hω).2.2
  rw [magnetization,← hω.2,transverse_eq hω.1.1.1]
  linarith

theorem Starts.series (hf : Starts D δ C p) (hp : Side p) (hd : 0 < δ)
    (hω : Maximal p ω) :
    ∃ (s : Series p.1 p.2.1 p.2.2 ω) (w : ℕ → ℕ), Tendsto w atTop atTop ∧
      ∀ i, Space D (w i) (s.p i) ∧ Tile.Quiet (s.p i).v δ C (pad (w i)) := by
  choose w hw q ha hb he hg using hf
  have ht : Tendsto (fun i => (q i).h) atTop (𝓝 0) :=
    squeeze_zero (fun i => (q i).field.le) hb stepSize_zero
  have hl := tendsto_atTop_mono hw tendsto_id
  have hv := to_maximal (z:=fun _ => p) (q:=q) hp hd tendsto_const_nhds ht hl ha hg hω
  exact ⟨⟨q,tendsto_atTop_mono (fun i => (ha i).length) (pad_large.comp hl),
    ht.congr (fun i => (he i).symm),hv⟩,w,hl,fun i => ⟨ha i,patch_iff.mpr (hg i)⟩⟩

theorem start (hr : Range D t K μ) (hp : Seed.Slice t K μ) (hd : 0 < δ)
    (hm : 32*δ < M t K μ) : ∃ C : ℝ, 1 ≤ C ∧ Starts D δ C (t,K,μ) := by
  obtain ⟨A,ha,hf⟩ := Seed.initial hp hd
  obtain ⟨C,hc,hu⟩ := bridge_scale D A hr.one (zero_le_one.trans ha)
  obtain ⟨ω,hω,he,_⟩ := M_attained t K μ
  refine ⟨C,hc,?_⟩
  intro i
  let h := min 1 (min δ (stepSize i))
  have hh : 0 < h := lt_min zero_lt_one (lt_min hd (stepSize_pos i))
  have hv : h ≤ 1 := min_le_left ..
  have hh' : h ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hs : h ≤ stepSize i := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨N,hN,hb⟩ := ((eventually_ge_atTop i).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (1/h)))).exists
  obtain ⟨q,hl,hp',he',hε,hq,hM⟩ := source_box hr.zone.pos hω.1 he hh (2*pad N)
  have hm' : 8*δ ≤ (amplitude q.state).re := by linarith
  have hl' : 2^N ≤ q.L := by
    have hi : 2^N ≤ pad N := Nat.pow_le_pow_right (by decide) (by omega : N ≤ 50*N)
    omega
  have hfloor : 1 ≤ (2:ℝ)^N * q.h := by rw [he']; exact (div_le_iff₀ hh).mp hb
  have hs' := he'.le.trans hv
  have hA := hf hq hs' hp' (by linarith) hfloor hl'
  exact ⟨N,hN,q,⟨hr,hq,hs',hfloor,hl⟩,he'.le.trans hs,hε.trans he'.symm,
    patch_iff.mp (hu hr hq hs' hA hm' hl)⟩

end XY.Square.Reach
