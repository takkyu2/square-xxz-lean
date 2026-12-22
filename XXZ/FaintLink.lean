module

public import XXZ.FaintFlow

/-!
# Turning a small Hellinger integral into a small probability
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Switch

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}
variable {m : Family l} {P B : Weights l} {T U : Moves l} {x y z : Cell}

theorem Flow.transfer (h : Flow l m) (ht : 0 < p.1) (y : Pts l) (a : Bool)
    (hk : ∀ᶠ i in F, Switch.TestFn (B i))
    (hv : Null (l := l) (fun i => Switch.travel (Diag.prob (m i)) (crossEdge l y a i)) B) :
    Null (l := l) (fun i => Diag.prob (m i)) B := by
  have hz := h.vanishes.div l.close.fst_nhds ht.ne'
  unfold Null at hv
  have he := hv.add (hz.const_mul 2)
  rw [zero_div,mul_zero,add_zero] at he
  let c := fun p : Parameters => 52*Switch.scale p.1 p.2.1 p.2.2/p.1 + 2
  have hc : Tendsto (fun i => c (l.z i)) F (𝓝 (c p)) := by
    have hd : ContinuousAt c p := by
      unfold c Switch.scale
      fun_prop (disch:=exact ht.ne')
    exact hd.tendsto.comp l.close
  refine nonlinear ?_ he hc ?_
  · filter_upwards [h.prob,hk] with i hi hj
    exact Switch.expect_nonneg hi.nonneg hj
  filter_upwards [l.zone,h.unit,hk] with i hi hu hb
  intro δ hδ
  have hd : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hy := Switch.compare_expect (Switch.prob_law hu) hδ (edge (l.L i) (y i) a) hb
  have hp := bare_profit (K:=(l.z i).2.1) (μ:=(l.z i).2.2) hi.pos hu hd (y i) a
  simp only [crossEdge,c,Pi.div_apply,div_eq_mul_inv,Prod.mk.eta] at hp hy ⊢
  linarith only [hy,hp]

theorem Flow.edge_aligned (h : Flow l m) (ht : 0 < p.1) (y : Pts l) (a : Bool) :
    Aligned (l := l) m (crossEdge l y a) := by
  constructor
  · intro k hk hv
    apply h.transfer (B := fun i => k i ∘ crossEdge l y a i) ht y a
      (hk.mono fun _ hi σ => hi _)
    have he := hv.travel h.prob hk (crossEdge l y a)
    unfold Null at he ⊢
    apply he.congr' (Eventually.of_forall ?_)
    intro i
    exact Switch.travel_pull _ _ _ (swap_twice _)
  · have hd := h.rep.mono fun i hi => Switch.deviation_test hi (crossEdge l y a i)
    apply h.transfer ht y a hd
    have hz := h.vanishes.div l.close.fst_nhds ht.ne'
    rw [zero_div] at hz
    refine squeeze_zero' ?_ ?_ hz
    · exact hd.mono fun _ hi => Switch.expect_nonneg (Switch.travel_nonneg _ _) hi
    filter_upwards [l.zone,h.unit] with i hi hu
    unfold crossEdge
    rw [Switch.deviation_weighted (ensemble_family hu)]
    exact bare_angle hi.pos hu _ _

end XY.Square.Faint
