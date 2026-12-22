module

public import XXZ.SourcesEqual

/-!
# Local response curves coincide throughout the disk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

def Leads (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (u : ℝ)
    (α β : ∀ i, SwapTail.Test (Site (d.road.L i))) :=
  ∀ᶠ i in (U : Filter ι), ∃ x,
    Leader (Tether.base (d.road.z i) _ + realField (d.s i) (J i) X Y u) x (α i) (β i)

structure Curve (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ)
    (o : Faint.Pts d.road) (b : Bool) (f : ℂ → ℂ) : Prop where
  smooth : Smooth 10 f
  real : ∀ x : ℝ, (x:ℂ) ∈ small → f x = value d J X (x • Y) o b
  imag : ∀ {u : ℝ}, |u| < 1/2 → ∀ {α β}, Leads d J X Y u α β →
    Tendsto (fun i => (Perron.avg (α i) (β i) (atom (o i) b):ℂ)) U (𝓝 (f (imaginary u)))

theorem curve (d : Regime U p) (J : Marks d κ) (h : Cone X Y) (o : Faint.Pts d.road) (b : Bool) :
    ∃ f, Curve d J X Y o b f := by
  have hh (i) : ∃ f, Zone (d.road.z i).1 (d.road.z i).2.1 → 0 < d.s i →
      Match (d.road.z i) (d.s i) (J i) X Y (o i) b f := by
    by_cases he : Zone (d.road.z i).1 (d.road.z i).2.1 ∧ 0 < d.s i
    · obtain ⟨f,hf⟩ := analytic_match he.1 he.2.le (J i) h (o i) b
      exact ⟨f,fun _ _ => hf⟩
    exact ⟨0,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose Q hQ using hh
  have hm : ∀ᶠ i in (U : Filter ι), Match (d.road.z i) (d.s i) (J i) X Y (o i) b (Q i) :=
    (d.road.zone.and d.pos).mono fun i hi => hQ i hi.1 hi.2
  obtain ⟨f,hf,ht⟩ := smooth_limit (hm.mono fun _ hi => hi.smooth)
  refine ⟨f,hf,?_,?_⟩
  · intro x hx
    exact tendsto_nhds_unique (ht _ hx) ((value_limit d J X (x • Y) o b).congr'
      (hm.mono fun _ hi => (hi.real _ hx).symm))
  intro u hu α β hl
  refine (ht _ (imag_mem hu)).congr' ?_
  filter_upwards [hm,hl] with i hi hli
  obtain ⟨x,hx⟩ := hli
  exact hi.imag u hu _ _ _ hx

theorem disk_eq (hf : Smooth x f) (hg : Smooth y g)
    (he : ∀ r : ℝ, (r:ℂ) ∈ small → f r = g r) : Set.EqOn f g small := by
  refine (hf.diff.analyticOnNhd small_open).eqOn_of_preconnected_of_frequently_eq
    (hg.diff.analyticOnNhd small_open) (convex_ball _ _).isPreconnected small_zero ?_
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).continuousWithinAt
        (s:=Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using (ne_of_gt (show 0 < y from hy))
  have hn := (ht.mono_right nhdsWithin_le_nhds).eventually (small_open.mem_nhds small_zero)
  exact ht.frequently (hn.mono fun r hr => he r hr).frequently

end XY.Square.Sources
