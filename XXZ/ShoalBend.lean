module

public import XXZ.ShoalLift

/-!
# Horizontal displacement at a paired turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3)

theorem at_turn {A : Site L → ℝ} (e : Edge L)
    (v : Film L N) (i : Fin N)
    (he : A e.1 ≠ A (tip e) → v i e.1 = v i (tip e) ∧ v (i+1) e.1 = v (i+1) (tip e)) :
    ∑ x, value v (enter ho i x) * (A x - A (Equiv.swap e.1 (tip e) x)) =
      (A e.1 - A (tip e)) * (Canal.current ho (v i) e.1 - Canal.current ho (v (i+1)) e.1) := by
  let f (x : Site L) := value v (enter ho i x) * (A x - A (Equiv.swap e.1 (tip e) x))
  have hh : ∑ x, f x = ∑ x ∈ ({e.1,tip e} : Finset (Site L)), f x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have hg : x ≠ e.1 ∧ x ≠ tip e := by simpa using hx
    simp [f,Equiv.swap_apply_of_ne_of_ne hg.1 hg.2]
  have hn : e.1 ≠ tip e := neighbor_ne _ _ _
  rw [hh,sum_insert (by simp [hn]),sum_singleton]
  dsimp only [f]
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
  by_cases hx : A e.1 = A (tip e)
  · simp [hx]
  have ht : shade ho (tip e) = 0 ↔ shade ho e.1 ≠ 0 := by
    rw [shade_tip]; exact (show ∀ z : ZMod 2, z+1=0 ↔ z≠0 by decide) _
  obtain ⟨ha,hb⟩ := he hx
  by_cases h : shade ho e.1 = 0 <;>
    simp [Canal.current,Crown.sign,value,enter,h,ht,ha,hb] <;> ring

end XY.Square.Shoal
