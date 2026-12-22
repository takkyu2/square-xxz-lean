module

public import XXZ.DawnHandles

/-!
# Erasing a set of allowed letter positions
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

abbrev Atom (L N : ℕ) := Fin N × Record L
abbrev Mask (L N : ℕ) := Finset (Atom L N)

def costAt (t K δ : ℝ) (z : Atom L N) := 2*(δ*rate t K z.2)

def fee (t K δ : ℝ) (D : Mask L N) := ∑ z ∈ D, costAt t K δ z

def rub (D : Mask L N) (u : Story L N) (i : Fin N) : Letter L :=
  if ∃ m, u i = some m ∧ (i,m) ∈ D then none else u i

variable {D : Mask L N} {z : Atom L N}

omit [NeZero N] in
theorem rub_nil (u : Story L N) : rub ∅ u = u := by ext; simp [rub]

omit [NeZero N] in
theorem rub_insert (D : Mask L N) (u : Story L N) (i : Fin N) (m : Record L) :
    rub (insert (i,m) D) u =
      if u i = some m then rub D (change u i none) else rub D u := by
  funext j
  by_cases h : j = i
  · subst j
    split
    · rename_i hh
      simp [rub,hh]
    rename_i hh
    simp [rub,exists_or, and_or_left,hh]
  split <;> simp [rub,h,change_other h]

omit [NeZero N] in
theorem rub_add (hu : u i = none) (hm : (i,m) ∈ D) :
    rub D (change u i (some m)) = rub D u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rub,hm,hu]
  simp [rub,change_other h]

omit [NeZero N] in
theorem rub_idle (h : rub D u i = none) (hu : u i = some m) : (i,m) ∈ D := by
  simpa [rub,hu] using h

omit [NeZero N] in
theorem rub_none (D : Mask L N) (hu : u i = none) : rub D u i = none := by simp [rub,hu]

end XY.Square.Harbor
