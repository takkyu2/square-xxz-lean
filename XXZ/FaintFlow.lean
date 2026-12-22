module

public import XXZ.FaintProfit
public import XXZ.FaintRoad

/-!
# Vanishing errors under varying one-edge marginals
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

theorem nonlinear {x y c : ι → ℝ} (hx : ∀ᶠ i in F, 0 ≤ x i) (hy : Tendsto y F (𝓝 0))
    (hc : Tendsto c F (𝓝 a)) (h : ∀ᶠ i in F, ∀ δ : ℝ, δ ∈ Set.Icc (0:ℝ) (1/2) →
    δ/2 * x i ≤ y i + c i * δ^2) : Tendsto x F (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let D := |a|+1
  have hd : 0 < D := by unfold D; positivity
  let δ := min (1/2) (ε/(4*D))
  have hv : 0 < δ := lt_min (by norm_num) (by positivity)
  have hu : δ ≤ ε/(4*D) := min_le_right _ _
  have hk := (le_div_iff₀ (by positivity : 0 < 4*D)).mp hu
  have ht : a < D := (le_abs_self a).trans_lt (lt_add_one _)
  filter_upwards [hx,h,hc.eventually (ge_mem_nhds ht),
    hy.eventually (gt_mem_nhds (show 0 < δ*ε/4 by positivity))] with i hi hj hn hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hi,← mul_lt_mul_iff_right₀ hv]
  linarith only [hj δ ⟨hv.le,min_le_left _ _⟩,show y i < δ*ε/4 from hm,
    mul_le_mul_of_nonneg_right (show c i ≤ D from hn) (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hk hv.le]

abbrev Family (l : Road F p) := ∀ i, Table (Site (l.L i))

structure Flow (l : Road F p) (m : Family l) : Prop where
  unit : ∀ᶠ i in F, m i ∈ ensembles (Site (l.L i))
  vanishes : Tendsto (fun i =>
    total (l.z i).1 (l.z i).2.1 (l.z i).2.2 (l.L i) (m i) - bottom (l.z i) (l.L i)) F (𝓝 0)

abbrev Weights (l : Road F p) := ∀ i, Config (Site (l.L i)) → ℝ
abbrev Moves (l : Road F p) := ∀ i, Equiv.Perm (Config (Site (l.L i)))

def Null (P k : Weights l) :=
  Tendsto (fun i => Switch.expect (P i) (k i)) F (𝓝 0)

def Aligned (m : ∀ i, Table (Site (l.L i))) (T : Moves l) :=
  (∀ k : Weights l, (∀ᶠ i in F, Switch.TestFn (k i)) → Null (l := l) (fun i => Diag.prob (m i)) k →
    Null (l := l) (fun i => Diag.prob (m i)) (fun i => k i ∘ T i)) ∧
  Null (l := l) (fun i => Diag.prob (m i)) (fun i σ => Switch.deviation (m i) σ (T i σ))

def stride (l : Road F p) (x y : Cell) : Moves l := fun i => across x y (l.L i)

variable {P B : Weights l} {T U : Moves l}

theorem Null.travel (hv : Null (l := l) P B) (hp : ∀ᶠ i in F, Switch.ProbLaw (P i))
    (hk : ∀ᶠ i in F, Switch.TestFn (B i)) (T : Moves l) :
    Null (l := l) (fun i => Switch.travel (P i) (T i)) B := by
  refine squeeze_zero' (g := fun i => √(Switch.expect (P i) (B i)) * √2) ?_ ?_ ?_
  · filter_upwards [hk] with i hi
    exact Switch.expect_nonneg (Switch.travel_nonneg _ _) hi
  · filter_upwards [hp,hk] with i hi hj
    exact Switch.expect_cs hi hj (T i)
  simpa using (show Tendsto _ _ _ from (Tendsto.sqrt hv).mul_const (Real.sqrt 2))

variable {m : Family l}

theorem Flow.prob (h : Flow l m) : ∀ᶠ i in F, Switch.ProbLaw (Diag.prob (m i)) :=
  h.unit.mono fun _ hi => Switch.prob_law hi

theorem Flow.rep (h : Flow l m) : ∀ᶠ i in F, Rep (m i) :=
  h.unit.mono fun _ hi => ensemble_family hi

def crossEdge (l : Road F p) (y : ∀ i, Site (l.L i)) (a : Bool) : Moves l :=
  fun i => swap (edge (l.L i) (y i) a)

end XY.Square.Faint
