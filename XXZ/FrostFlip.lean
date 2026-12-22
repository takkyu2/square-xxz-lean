module

public import XXZ.FrostExact
public import XXZ.WallLink

/-!
# The Hermitian part of a diagonal similarity of an exchange operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem herm (f : Field X) : (diag f).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [diag,h,Ne.symm]

theorem herm_gauge (f : Field X) : (gauge f).IsHermitian := herm _

theorem adj_rotate (e : Edge L) : (Walls.rotate e).IsHermitian := by
  ext σ τ
  have h : (e ∉ walls τ ∧ switch e τ = σ) ↔ (e ∉ walls σ ∧ switch e σ = τ) :=
    ⟨reverse_rotate,reverse_rotate⟩
  simp only [conjTranspose_apply,Walls.rotate,of_apply,h]
  split <;> simp

theorem conjugate_adj (f : Field X) (ha : A.IsHermitian) :
    (conjugate f A)ᴴ = conjugate (-f) A := by
  rw [conjugate,conjugate,conjTranspose_mul,conjTranspose_mul,(herm_gauge _).eq,
    (herm_gauge _).eq,ha.eq,neg_neg,mul_assoc]

theorem conjugate_ev (f : Field (Site L)) (e : Edge L) (ψ : Wave (Site L)) :
    ev ψ (conjugate f (Walls.rotate e)) =
      ∑ σ, if e ∈ walls σ then 0 else
        (Real.exp (f σ - f (switch e σ)):ℂ) * (conj (ψ σ) * ψ (switch e σ)) := by
  rw [ev]
  refine sum_congr rfl fun σ _ => ?_
  rw [conjugate,gauge,gauge,diag,diag,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    mulVec_diagonal,rotate_mv]
  by_cases h : e ∈ walls σ
  · rw [ite_eq_left h,ite_eq_left h,mul_zero,mul_zero]
  rw [ite_eq_right h,ite_eq_right h,mulVec_diagonal,sub_eq_add_neg,Real.exp_add,
    Complex.ofReal_mul,Pi.neg_apply]
  ring

theorem swap_weight (ψ : Wave (Site L)) (e : Edge L) :
    ∑ σ, ‖ψ (switch e σ)‖^2 = mass ψ := by
  have he : Function.Involutive (switch e) := by intro x; ext; simp [switch]
  exact Equiv.sum_comp he.toPerm (fun σ => ‖ψ σ‖^2)

end XY.Square.Frost
