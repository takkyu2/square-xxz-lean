module

public import XXZ.CanalGrowth

/-!
# The positive kernel for a transition with optional cuts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (d : Frame L)

def normal (t K δ : ℝ) (l : Letter L) (σ τ : Config (Site L)) : ℝ :=
  match l with
  | none => if σ = τ then 1 else 0
  | some m => Crown.mass t K δ (some m) *
      ((if Allowed (some m) σ τ then Real.exp (d.f m.1 σ - d.f m.1 τ) else 0)
        + if m ∈ d.cut ∧ Quiet m.1 σ τ then 4 else 0)

theorem scale_entry (f : Frost.Field X) (A : Op X) (σ τ : Config X) :
    conjugate f A σ τ = A σ τ * (Real.exp (f σ - f τ):ℂ) := by
  simp only [conjugate,Frost.gauge,Frost.diag,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Pi.neg_apply,sub_eq_add_neg,Real.exp_add,Complex.ofReal_mul]
  ring

theorem skew_entry (m : Record L) (σ τ : Config (Site L)) :
    skew d m σ τ =
      ((if Allowed (some m) σ τ then Real.exp (d.f m.1 σ - d.f m.1 τ) else 0:ℝ):ℂ) := by
  rw [skew,scale_entry]
  change localOp (some m) σ τ * _ = _
  rw [local_eq]
  split <;> simp

theorem extra_entry (m : Record L) (σ τ : Config (Site L)) :
    extra d m σ τ = ((if m ∈ d.cut ∧ Quiet m.1 σ τ then 4 else 0:ℝ):ℂ) := by
  by_cases h : m ∈ d.cut
  · simp [extra,h,Matrix.smul_apply,free_entry,ends_match]
    split <;> simp
  simp [extra,h]

end XY.Square.Canal
