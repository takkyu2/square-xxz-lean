module

public import XXZ.HarborBound

/-!
# A local specification for uniform connections by extra bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

def work (u : Story L N) := (univ.filter fun i => u i ≠ none).card

def light (δ c : ℝ) (u : Story L N) := δ * work u ≤ c

omit [NeZero N] in
theorem rub_light {D : Mask L N} (hd : 0 < δ) (h : light δ c u) :
    light δ c (rub D u) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hd.le) h
  exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,
    fun he => (mem_filter.mp hi).2 (rub_none D he)⟩)

def together (p : Layout L N) (u : Story L N) (i : p.Blocks) :=
  ∀ x y, loc p x = i → loc p y = i → atMark u x = atMark u y

/-- The uniformly priced reserve and the extra local regularity test. -/
structure Deck (p : Layout L N) (t K δ a c : ℝ) (M : ℕ) where
  P : p.Blocks → ListOf L N
  R : p.Blocks → Story L N → Prop
  valid : ∀ i, weak (used (P i))
  close : ∀ i, fee t K δ (used (P i)) ≤ 1/2
  apart : ∀ i j, i ≠ j → Disjoint (used (P i)) (used (P j))
  offer : ∀ i u, light δ c u → feasible t K δ a u M (P i)
  join : ∀ i u D, weak D → R i (rub D u) → good (P i) u → together p u i

end XY.Square.Harbor
