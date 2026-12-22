module

public import XXZ.FaintTrans
public import XXZ.FlipZero

/-!
# The angular defect for soft occupation amplitudes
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

theorem Flow.fault_zero (h : Flow l m) (ht : 0 < p.1) (x y : Cell) :
    Tendsto (fun i => ∑ σ, fault (m i) σ (stride l x y i σ)) F (𝓝 0) := by
  have he := (h.any ht x y).2
  unfold Null at he
  have hh := (he.const_mul 2).sqrt
  rw [mul_zero,Real.sqrt_zero] at hh
  exact squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => fault_nn ..)
    (h.unit.mono fun i hi => fault_sum hi (stride l x y i)) hh

def error (v : Wave X) [DecidableEq X] (x y : X) :=
  ∑ σ, ‖(‖v (Diag.flip x y σ)‖:ℂ)*v σ - (‖v σ‖:ℂ)*v (Diag.flip x y σ)‖

theorem error_nn [DecidableEq X] (v : Wave X) (x y : X) : 0 ≤ error v x y :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem error_eq [DecidableEq X] (v : Wave X) (x y : X) :
    error v x y = ∑ σ, fault (pureMoments v) σ (Diag.flip x y σ) := by
  refine sum_congr rfl fun σ _ => ?_
  let w := fun _ : Unit => v
  have he := angular_equal w σ (Diag.flip x y σ)
  simp only [w,family,Fintype.sum_unique,rad,Diag.prob_pure,Real.sqrt_sq (norm_nonneg _)] at he
  have hv := fault_nn (pureMoments v) σ (Diag.flip x y σ)
  simp only [fault,rad,Diag.prob_pure,Real.sqrt_sq (norm_nonneg _)] at hv ⊢
  apply le_antisymm
  · exact le_of_sq_le_sq he.le hv
  exact le_of_sq_le_sq he.ge (norm_nonneg _)

def flat (l : Road F p) (v : Vecs l) (x y : Cell) (i : ι) :=
  error (v i) (project (l.L i) x) (project (l.L i) y)

theorem Soft.unit_flow (h : Soft l α) (hu : ∀ᶠ i in F, mass (α i) = 1) :
    Flow l (fun i => pureMoments (α i)) := by
  refine ⟨hu.mono fun _ hi => pure_ensemble hi, h.zero.congr' ?_⟩
  filter_upwards [hu] with i hi
  rw [cost_eq,total_pure,hi,mul_one]

theorem Soft.unit_error (h : Soft l α) (hu : ∀ᶠ i in F, mass (α i) = 1) (ht : 0 < p.1)
    (x y : Cell) : Tendsto (flat l α x y) F (𝓝 0) := by
  unfold flat
  simp only [error_eq]
  exact (h.unit_flow hu).fault_zero ht x y

end XY.Square.Faint
