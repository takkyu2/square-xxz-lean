module

public import XXZ.DikeTouch

/-!
# At most one changed sample in time and one column in space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def switches (p : Layout L N) (n r : ℕ) (z w : Mark L N) :=
  univ.filter fun j : Pulse n r => point p j z ≠ point p j w

theorem count_time (hp : Sleet.Fits p n (8*r)) (z : Mark L N) :
    (switches p n r z (time z)).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  apply clock_inj
  have h₁ := at_time hp (mem_filter.mp hj).2
  have h₂ := at_time hp (mem_filter.mp hk).2
  omega

theorem count_space (hp : Sleet.Fits p n (8*r)) (b : Bool) (z : Mark L N) :
    (switches p n r z (space b z)).card ≤ n := by
  refine le_trans ?_ (show (univ : Finset (Fin n)).card ≤ n by simp)
  refine card_le_card_of_injOn Prod.snd (fun j _ => mem_univ _) ?_
  intro j hj k hk he
  apply Prod.ext _ he
  apply row_inj
  have h₁ := at_space hp b (mem_filter.mp hj).2
  have h₂ := at_space hp b (mem_filter.mp hk).2
  omega

end XY.Square.Dike
