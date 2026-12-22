module

public import XXZ.FaintLink

/-!
# Control under any fixed finite transposition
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

theorem Aligned.congr (h : Aligned (l := l) m T) (he : ∀ᶠ i in F, T i = U i) :
    Aligned (l := l) m U := by
  constructor
  · intro k hk hv
    refine Tendsto.congr' ?_ (h.1 k hk hv)
    filter_upwards [he] with i hi
    simp only [hi]
  · refine Tendsto.congr' ?_ h.2
    filter_upwards [he] with i hi
    simp only [hi]

theorem Flow.self (h : Flow l m) (x : Cell) : Aligned (l := l) m (stride l x x) := by
  have he : stride l x x = (fun _ => Equiv.refl _) := by ext i σ j; simp [stride,across,Diag.flip]
  rw [he]
  refine ⟨fun _ _ hv => hv,?_⟩
  have hu (i) (hi : Rep (m i)) : Switch.expect (Diag.prob (m i)) (fun σ => Switch.deviation (m i) σ σ) = 0 := by
    apply sum_eq_zero
    intro σ _
    have hh := Switch.deviation_product hi σ σ
    rw [Switch.affinityAt,Real.mul_self_sqrt (Diag.nonneg hi σ)] at hh
    exact hh.trans (sub_self _)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (h.rep.mono fun i hi => (hu i hi).symm)

theorem Flow.trans (h : Flow l m) (ht : Aligned (l := l) m T) (hu : Aligned (l := l) m U) :
    Aligned (l := l) m (fun i => (T i).trans (U i)) := by
  refine ⟨fun k hk hv => ht.1 (fun i => k i ∘ U i) (hk.mono fun i hi σ => hi (U i σ)) (hu.1 k hk hv),?_⟩
  have hv := ht.1 (fun i σ => Switch.deviation (m i) σ (U i σ))
    (h.rep.mono fun i hi => Switch.deviation_test hi (U i)) hu.2
  have ht' := ht.2
  unfold Null at ht' hv ⊢
  have hz := Tendsto.const_mul (2:ℝ) (Tendsto.add ht' hv)
  rw [add_zero,mul_zero] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [h.unit] with i hi
    exact Switch.expect_nonneg (Switch.prob_law hi).nonneg
      (Switch.deviation_test (ensemble_family hi) _)
  filter_upwards [h.unit] with i hu
  have hi := ensemble_family hu
  unfold Switch.expect
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (Switch.deviation_triangle hi _ _ _) ((Switch.prob_law hu).nonneg σ)

theorem Flow.link (h : Flow l m) (ht : 0 < p.1) (x : Cell) (a : Bool) :
    Aligned (l := l) m (stride l x (x + step a)) := by
  apply (h.edge_aligned ht (fun i => project (l.L i) x) a).congr
  exact Eventually.of_forall fun i => by simp only [stride,across,project_add]; rfl

theorem Aligned.symm (h : Aligned (l := l) m (stride l x y)) :
    Aligned (l := l) m (stride l y x) := by
  apply h.congr
  exact Eventually.of_forall fun i => by ext σ j; simp [stride,across,Diag.flip,Equiv.swap_comm]

theorem Flow.chain (h : Flow l m) (hx : Aligned (l := l) m (stride l x y))
    (hy : Aligned (l := l) m (stride l y z)) : Aligned (l := l) m (stride l x z) := by
  by_cases he : x = y
  · rwa [he]
  by_cases hf : x = z
  · rw [hf]
    exact h.self _
  apply (h.trans hy (h.trans hx hy)).congr
  filter_upwards [l.far.eventually (project_eventually_eq x y),
    l.far.eventually (project_eventually_eq x z)] with i hu hv
  ext σ j
  have hw := Equiv.swap_mul_swap_mul_swap (mt hu he) (mt hv hf)
  rw [Equiv.swap_comm (project (l.L i) z)] at hw
  exact congrArg σ (congrArg (fun q : Equiv.Perm (Site (l.L i)) => q j) hw)

theorem Flow.any (h : Flow l m) (ht : 0 < p.1) (x y : Cell) :
    Aligned (l := l) m (stride l x y) := by
  let f := fun u => Aligned (l := l) m (stride l x u)
  have hs (a : Bool) (z) : f (z + step a) = f z := by
    have hw := h.link ht z a
    exact propext ⟨fun hh => h.chain hh hw.symm,fun hh => h.chain hh hw⟩
  change f y
  rw [constant_of_steps f hs y,← constant_of_steps f hs x]
  exact h.self _

end XY.Square.Faint
