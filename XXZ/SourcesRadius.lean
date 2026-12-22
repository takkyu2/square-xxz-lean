module

public import XXZ.SourcesCurve

/-!
# Radius inequality on the imaginary axis for every marked site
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
variable {α β : ∀ i, SwapTail.Test (Site (d.road.L i))}

theorem winning (d : Regime U p) (J : Marks d κ) (h : Cone X Y) (hu : |u| < 1/2) :
    ∃ α β, Leads d J X Y u α β ∧
      (∀ᶠ i in (U : Filter ι), Tether.Data (d.road.z i) (bill (d.s i) X)
        (fun n => 6^n) (α i) (β i)) ∧
      ∀ᶠ i in (U : Filter ι), Tether.Linked (α i) (β i) := by
  have hh (i) : ∃ α β : SwapTail.Test (Site (d.road.L i)),
      Zone (d.road.z i).1 (d.road.z i).2.1 → 0 < d.s i →
      (∃ x, Leader (Tether.base (d.road.z i) _ + realField (d.s i) (J i) X Y u) x α β) ∧
        Tether.Data (d.road.z i) (bill (d.s i) X) (fun n => 6^n) α β ∧ Tether.Linked α β := by
    by_cases he : Zone (d.road.z i).1 (d.road.z i).2.1 ∧ 0 < d.s i
    · obtain ⟨x,α,β,h₁,h₂,h₃⟩ := obtain_leader he.1 he.2 (J i) h hu
      exact ⟨α,β,fun _ _ => ⟨⟨x,h₁⟩,h₂,h₃⟩⟩
    exact ⟨0,0,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose α β he using hh
  have hi := (d.road.zone.and d.pos).mono (fun i hi => he i hi.1 hi.2)
  exact ⟨α,β,hi.mono fun _ h => h.1,hi.mono fun _ h => h.2.1,hi.mono fun _ h => h.2.2⟩

theorem Curve.all_offsets (hf : Curve d J X Y o b f) (h : Cone X Y)
    (hu : |u| < 1/2) (hl : Leads d J X Y u α β) (v : Cell) :
    Tendsto (fun i => Perron.avg (α i) (β i) (atom (shiftSite (o i) v) b)) U
      (𝓝 (f (imaginary u)).re) := by
  obtain ⟨g,hg⟩ := curve d J h (offset d o v) b
  have he := disk_eq hf.smooth hg.smooth fun x hx => by
    rw [hf.real _ hx,hg.real _ hx,value_move]
  rw [he (imag_mem hu)]
  exact Complex.continuous_re.continuousAt.tendsto.comp (hg.imag hu hl)

theorem Curve.real_axis (hf : Curve d J X Y o b f) (hu : |u| < 1/2)
    (hl : Leads d J X Y u α β) : (f (imaginary u)).im = 0 := by
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hf.imag hu hl))
    (tendsto_const_nhds.congr fun _ => (Complex.ofReal_im _).symm)

theorem radius (hf : Curve d J X Y o false f) (hg : Curve d J X Y o true g)
    (h : Cone X Y) (hu : |u| < 1/2) :
    (f (imaginary u)*g (imaginary u)).re ≤ magnetization p ^ 2 / 4 := by
  obtain ⟨α,β,hl,hc,hr⟩ := winning d J h hu
  have hs : Tendsto (fun i => bill (d.s i) X) U (𝓝 0) := by
    simpa only [bill,zero_mul] using d.zero.mul ((d.zero.mul_const 2).add_const (amount X))
  rw [Complex.mul_re,hf.real_axis hu hl,zero_mul,sub_zero,mul_comm]
  exact linked_radius (d:=d.road) d.ht hs hc hr o (hg.all_offsets h hu hl)
    (hf.all_offsets h hu hl)

end XY.Square.Sources
