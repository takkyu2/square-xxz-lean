module

public import XXZ.FaintForms

/-!
# Uniform source bounds in the norm closure of the soft subspace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

theorem Soft.mild (h : Soft l α) : Mild l α := by
  refine ⟨α,h,?_⟩
  simp [Tiny,mass]
  exact tendsto_const_nhds

theorem Mild.small (h : Mild l α) : Small l α := by
  obtain ⟨β,hb,hd⟩ := h
  simpa using hb.small.sub hd.small

theorem Mild.bound (h : Mild l α) (ht : 0 < p.1) (ha : magnetization p < a)
    (he : 0 < ε) (A : Ops l) (hn : ∀ᶠ i in F, ‖A i‖ ≤ 1)
    (hb : ∀ s : ℝ, 0 < s → ∀ᶠ i in F, ∀ u : Wave (Site (l.L i)),
      rate (gen (l.z i) (l.L i)) (W 0) s ≤ a →
      2*(ev u (A i)).re ≤ a*mass u + cost (l.z i) u / s) :
    ∀ᶠ i in F, 2*(ev (α i) (A i)).re ≤ a*mass (α i) + ε := by
  have hu := h.small
  obtain ⟨β,hg,hd⟩ := h
  obtain ⟨s,N,hs,hh⟩ := Pin.uniform ht ha
  have hx := (((hg.zero.div_const s).add
    ((hd.masses hu).const_mul a))).sub ((hd.form hu hn).const_mul 2)
  simp only [zero_div,mul_zero,add_zero,sub_zero] at hx
  filter_upwards [hb s hs,l.far.eventually (eventually_ge_atTop N),
    l.close.eventually (Metric.ball_mem_nhds p hs),l.zone,hx.eventually (ge_mem_nhds he)] with
    i hi hN hu hv hq
  have hh' := hi (β i) (hh (l.z i) (Metric.mem_ball.mp hu) hv _ hN 0).le
  linarith only [hh',hq]

theorem Mild.site (h : Mild l α) (ht : 0 < p.1) (ha : magnetization p < a)
    (he : 0 < ε) (j : Pts l) :
    ∀ᶠ i in F, 2*(ev (α i) (ladder (j i) false)).re ≤ a*mass (α i) + ε := by
  apply h.bound ht ha he (fun i => ladder (j i) false)
    (Eventually.of_forall fun _ => ladder_op_norm ..)
  exact fun _ hs => l.zone.mono fun _ hi u hh => mag_bound hi hs hh _ _

theorem Mild.avg (h : Mild l α) (ht : 0 < p.1) (ha : magnetization p < a)
    (he : 0 < ε) (R : ι → ℕ) :
    ∀ᶠ i in F, 2*(ev (α i) (wide (l.L i) (R i) false)).re ≤ a*mass (α i) + ε := by
  apply h.bound ht ha he (fun i => wide (l.L i) (R i) false)
    (Eventually.of_forall fun _ => wide_norm ..)
  exact fun _ hs => l.zone.mono fun _ hi u hh => Tower.avg_bound hi hs (ground _ _) hh _ _

end XY.Square.Faint
