module

public import XXZ.HelmPivot

/-!
# Bounded walks in a finite set of sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Helm

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

inductive Walk (X : Finset (Site L)) : Site L → Site L → ℕ → Prop
  | stop {a : Site L} {n : ℕ} : a ∈ X → Walk X a a n
  | step {a b c : Site L} {e : Edge L} {n : ℕ} : a ∈ X → ends e a b → Walk X b c n → Walk X a c (n+1)

theorem Walk.left (h : Walk X a b n) : a ∈ X := by cases h <;> assumption

theorem Walk.right (h : Walk X a b n) : b ∈ X := by
  induction h with
  | stop h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.mono {k : ℕ} (h : Walk X a b n) (hk : n ≤ k) : Walk X a b k := by
  induction h generalizing k with
  | stop h => exact .stop h
  | step h₁ h₂ _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .step h₁ h₂ (ih (by omega))

theorem Walk.join {k : ℕ} (h : Walk X a b n) (h' : Walk X b c k) :
    Walk X a c (n+k) := by
  induction h with
  | stop => exact h'.mono (by omega)
  | step h₁ h₂ _ ih => rw [Nat.succ_add];exact .step h₁ h₂ (ih h')

theorem Walk.rev (h : Walk X a b n) : Walk X b a n := by
  induction h with
  | stop h => exact .stop h
  | step h₁ h₂ h₃ ih => exact ih.join (.step h₃.left h₂.symm (.stop h₁))

theorem ends.inside (h : ends e a b) (ha : a ∈ X) (hb : b ∈ X) : inside X e := by
  rcases h with h|h <;> simp [Helm.inside,h.1,h.2,ha,hb]

end XY.Square.Helm
