module

public import XXZ.PierBox

/-!
# Continuity of the two generator terms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (T : Finset (Record L)) (U : Finset (Site L)) (S : Finset (Edge L))

theorem diagonal_cont (a : ℝ) :
    Continuous fun r : Pair S a => Frost.diag (matrix ho T U r).V := by
  apply continuous_matrix
  intro σ τ
  by_cases h : σ = τ
  · subst τ
    simp only [Frost.diag,diagonal_apply_eq,matrix,probe,force,forceAt]
    apply Complex.continuous_ofReal.comp
    apply continuous_finsetSum
    intro e _
    exact (continuous_const.mul ((cont e).comp continuous_fst)).mul continuous_const
  simp [Frost.diag,diagonal_apply_ne _ h,continuous_const]

theorem entry_cont (a : ℝ) (e : Edge L) (σ : Config (Site L)) :
    Continuous fun r : Pair S a => (matrix ho T U r).f e σ :=
  ((cont e).comp continuous_snd).mul continuous_const

theorem other_cont (t K a : ℝ) :
    Continuous fun r : Pair S a =>
      primary (matrix ho T U r) t K + excess (matrix ho T U r) t K := by
  apply Continuous.add _ (continuous_const (y:=excess (probe ho 0 0 T U).toFrame t K))
  apply continuous_finsetSum
  intro m _
  apply continuous_matrix
  intro σ τ
  simp only [Matrix.smul_apply,smul_eq_mul,skew,scale_entry]
  apply Continuous.const_mul
  exact continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((entry_cont ho T U S a m.1 σ).sub (entry_cont ho T U S a m.1 τ))))

end XY.Square.Pier
