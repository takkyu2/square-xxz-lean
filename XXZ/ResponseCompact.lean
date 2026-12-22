module

public import XXZ.ResponseCenter

/-!
# Uniform families on the half-radius disk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}

structure Smooth (a : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F small
  bound : ∀ z ∈ small, ‖F z‖ ≤ a

theorem compact [l.NeBot] {P : ι → ℂ → ℂ} (h : ∀ᶠ i in l, Smooth a (P i)) :
    ∃ (u : Ultrafilter ι) (G : ℂ → ℂ), (u : Filter ι) ≤ l ∧ Smooth a G ∧
      ∀ z ∈ small, Tendsto (fun i => P i z) u (𝓝 (G z)) := by
  have hb : BoundedNear l P small := by
    intro z hz
    obtain ⟨r,hr,ha⟩ := Metric.isOpen_iff.mp small_open _ hz
    exact ⟨r,hr,ha,a,h.mono fun _ hi w hw => hi.bound _ (ha hw)⟩
  obtain ⟨u,G,hu,hG,ht⟩ := normal small_open hb (h.mono fun _ hi => hi.diff)
  exact ⟨u,G,hu,⟨hG,fun z hz => le_of_tendsto (ht _ hz).norm
    ((h.filter_mono hu).mono fun _ hi => hi.bound _ hz)⟩,ht⟩

theorem smooth_limit {u : Ultrafilter ι} {P : ι → ℂ → ℂ}
    (h : ∀ᶠ i in (u : Filter ι), Smooth a (P i)) :
    ∃ G, Smooth a G ∧ ∀ z ∈ small, Tendsto (fun i => P i z) u (𝓝 (G z)) := by
  obtain ⟨v,G,hv,hG,ht⟩ := compact h
  have he : v = u := Ultrafilter.coe_le_coe.mp hv
  subst v
  exact ⟨G,hG,ht⟩

theorem quotient_smooth (h : Family J) (d : Word X) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), Smooth (3^d.length*(2^d.length+1)) (quotient (test X r) J d) := by
  obtain ⟨H,hH,he⟩ := h.zero
  have hh : (J 0).trace ≠ 0 := by rw [he]; exact trace_exp hH
  have hu : ‖ratio (J 0) (taps d)‖ < 2^d.length+1 := by
    rw [he]
    exact ((center hH _).trans (taps_norm _)).trans_lt (lt_add_one _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin,(quotient_limit J d hh).norm.eventually (gt_mem_nhds hu)] with r hr hr' hq
  refine ⟨?_,fun _ hz => (h.cascade hr hr' hz d).trans
    (mul_le_mul_of_nonneg_left (le_of_lt hq) (by positivity))⟩
  have hd := (h.diffQuot hr hr' good_one (taps d)).mono (show small ⊆ disk from fun _ hw => small_disk hw)
  unfold quotient
  unfold quot at hd
  simpa using hd

theorem Family.smooth (h : Family J) (i : X) (b : Bool) :
    ∃ G, Smooth 10 G ∧ ∀ z ∈ small, (J z).trace ≠ 0 → G z = ratio (J z) (arm i b) := by
  obtain ⟨u,F,hu,hF,ht⟩ := compact (quotient_smooth h [(i,b)])
  norm_num at hF
  refine ⟨fun z => F z - 1,⟨hF.diff.sub_const _,fun z hz => ?_⟩,?_⟩
  · refine (norm_sub_le ..).trans ?_
    rw [norm_one]
    linarith only [hF.bound z hz]
  intro z hz hn
  have he := tendsto_nhds_unique (ht _ hz) ((quotient_limit J [(i,b)] hn).mono_left hu)
  change F z - 1 = _
  rw [he]
  simp [ratio,taps,mul_add,add_div,div_self hn]

end XY.Square.Response
