module

public import XXZ.CanalSafe

/-!
# Staggered current and the two endpoint identity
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

variable (ho : 2 ∣ L+3)

def current (σ : Config (Site L)) (x : Site L) : ℝ := Crown.sign ho x * Facet.val (σ x)
def dot (A : Site L → ℝ) (σ : Config (Site L)) : ℝ := ∑ x, A x * current ho σ x

theorem current_tip (h : σ e.1 = σ (tip e)) :
    current ho σ (tip e) = -current ho σ e.1 := by
  rw [current,current,Frost.sign_tip,Int.cast_neg,neg_mul,h]

theorem dot_pair (A : Site L → ℝ) (h : σ e.1 = σ (tip e))
    (g : τ e.1 = τ (tip e)) (hq : Quiet e σ τ) :
    dot ho A σ - dot ho A τ =
      (A e.1 - A (tip e)) * (current ho σ e.1 - current ho τ e.1) := by
  let f (x : Site L) := A x * current ho σ x - A x * current ho τ x
  have he : ∑ x, f x = ∑ x ∈ ({e.1,tip e} : Finset (Site L)), f x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have hg : ¬incident e x := by simpa [incident] using hx
    simp [f,current,hq x hg]
  have hn : e.1 ≠ tip e := neighbor_ne _ _ _
  rw [dot,dot,← sum_sub_distrib,he,sum_insert (by simp [hn]),sum_singleton]
  dsimp only [f]
  rw [current_tip ho h,current_tip ho g]
  ring

def flow (H : Edge L → ℝ) (l : Letter L) (σ τ : Config (Site L)) : ℝ :=
  match l with
  | none => 0
  | some m => H m.1 * (current ho σ m.1.1 - current ho τ m.1.1)

theorem current_same {x : Site L} (h : σ x = τ x) :
    current ho σ x = current ho τ x := by simp only [current,h]

end XY.Square.Canal
