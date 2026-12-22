module

public import XXZ.RippleWide

/-!
# Spectral matching of wide strips and uniform currents at fixed positive frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Matrix Expansion Rill Jet
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}
variable {b : ℕ → ProbeBox t K μ} {ω : State} {W : ℕ → ℕ} {a : ℝ}

def spectrum (q : ProbeBox t K μ) (H : ℕ) := Rill.lines q.ground (strip q.L H)

theorem odd_limit (hb : Exhausts b)
    (hw : Tendsto (fun i => (b i).state) atTop (𝓝 ω))
    (hW : Tendsto W atTop atTop) (hL : ∀ᶠ i in atTop, 2*W i ≤ (b i).L) (hn : Odd n) :
    Tendsto (fun i => (spectrum (b i) (W i)).moment n) atTop
      (𝓝 (Expansion.probe (Expansion.field t K μ 0) (Expansion.flux t false) n ω)) := by
  have hh := wide (ω:=fun i => (b i).L) hW hL
  have hu := ((continuous_trace t K μ n).tendsto ((0,ω),1)).comp
    ((hb.vanishes.prodMk_nhds hw).prodMk_nhds hh)
  rw [← trace_one]
  exact hu.congr (fun i => (moments (b i).ground (b i).uniform _ hn).symm)

theorem response (hb : Matches b ω)
    (hw : Tendsto (fun i => (b i).state) atTop (𝓝 ω))
    (hW : Tendsto W atTop atTop) (hL : ∀ᶠ i in atTop, 2*W i ≤ (b i).L) (hν : 0 < ν) :
    Tendsto (fun i => (spectrum (b i) (W i)).response ν -
      ((b i).lines false).response ν) atTop (𝓝 0) := by
  have hp := Expansion.B_pos t K μ
  refine Lines.response_match (A:=fun i => spectrum (b i) (W i)) (B:=fun i => (b i).lines false)
    ?_ ?_ hν (fun i => controlled (b i).ground (b i).uniform (b i).range _)
      (fun i => (b i).controlled false) ?_
  · positivity
  · positivity
  intro n hn
  simpa only [sub_self] using (odd_limit hb.toExhausts hw hW hL hn).sub (hb.moment false hn)

theorem lower (ht : 0 < t) (ha : Agree t K μ) (hw : Minimizes t K μ ω)
    (hm : Matches b ω) (h₀ : Tendsto (fun i => (b i).state) atTop (𝓝 ω))
    (hW : Tendsto W atTop atTop) (hL : ∀ᶠ i in atTop, 2*W i ≤ (b i).L)
    (hl : ∀ᶠ i in atTop, ∀ ν : ℝ, 0 < ν →
      a ≤ 2*t*XY.G (b i).state - 2*(spectrum (b i) (W i)).response ν)
    {k : Bool} (ho : Optical t K μ k D) : a ≤ D := by
  obtain ⟨f,hf,hd⟩ := ho
  choose φ hg using exists_ground t K μ
  have hx := ((pure_exhausts (L:=id) ht tendsto_id hg).matches ha hw).neutral
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with ν hn
  obtain ⟨P,hp⟩ := hm.response_exists hn false
  have hp' : ResponseAt t K μ ω ν P := hp
  have he := tendsto_nhds_unique (BoxResponse.tendsto (hf ν hn) hg)
    (hp'.limit (N:=id) ht hn tendsto_id hg hx k)
  have hu := (response hm h₀ hW hL hn).add (hp b hm)
  simp only [sub_add_cancel,zero_add] at hu
  rw [he]
  exact ge_of_tendsto ((hm.axis.const_mul (2*t)).sub (hu.const_mul 2))
    (hl.mono fun _ hi => hi ν hn)

end XY.Square.Ripple
