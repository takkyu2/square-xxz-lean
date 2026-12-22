module

public import XXZ.RippleBound

/-!
# Convergence of every odd moment under pointwise profile convergence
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

def trace (c d : Weights) (n : ℕ) (f : State) (r : Cell → ℂ) := (entry c d n f r).re/2

theorem trace_one (c d : Weights) (n : ℕ) (f : State) :
    trace c d n f 1 = Expansion.probe c d n f := by rw [trace,entry,slice_one]; rfl

variable {α : Type} [TopologicalSpace α] {C : α → Weights} {F : α → State}
  {U : α → Cell → ℂ}

theorem continuous_subunit (hc : Continuous C) (hu : Continuous U)
    (hf : Continuous F) (z : Cell × Bool) :
    Continuous (fun x => subunit (C x) (U x) (F x) z) := by
  unfold subunit
  fun_prop

theorem continuous_slice (hc : Continuous C) (hu : Continuous U)
    (hf : Continuous F) : Continuous (fun x => slice (C x) (U x) (F x)) := by
  apply continuous_pi
  intro w
  induction w generalizing F with
  | nil => simp only [slice]; exact continuous_const
  | cons z w ih =>
    simp only [slice]
    apply Continuous.add
    · exact continuous_subunit (F:=fun x v => F x (v++w)) hc hu (by fun_prop) z
    exact ih (F:=fun x v => F x (z::v)) (by fun_prop)

theorem continuous_trace (t K μ : ℝ) (n : ℕ) :
    Continuous (fun x : (ℝ × State) × (Cell → ℂ) =>
      trace (Expansion.field t K μ x.1.1) (Expansion.flux t false) n x.1.2 x.2) := by
  have hc := (field_continuous t K μ).comp (show Continuous
    (fun x : (ℝ × State) × (Cell → ℂ) => x.1.1) by fun_prop)
  have hl := continuous_slice (continuous_const (y:=Expansion.flux t false))
    (continuous_snd (X:=ℝ × State) (Y:=Cell → ℂ)) (F:=fun x => x.1.2) (by fun_prop)
  have hi := continuous_iter hc hl n
  unfold trace entry
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_apply (Expansion.shape i)).comp hi)

end XY.Square.Ripple
