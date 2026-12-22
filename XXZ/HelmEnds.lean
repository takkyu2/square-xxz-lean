module

public import XXZ.HelmAct

/-!
# Oriented names for the two ends of a bond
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

def ends (e : Edge L) (a b : Site L) :=
  (e.1=a ∧ tip e=b) ∨ (e.1=b ∧ tip e=a)

theorem ends.symm (h : ends e a b) : ends e b a := Or.symm h

theorem ends.left (h : ends e a b) : Walls.incident e a :=
  h.imp (fun h => h.1.symm) (fun h => h.2.symm)

theorem ends.right (h : ends e a b) : Walls.incident e b := h.symm.left

theorem ends.distinct (h : ends e a b) : a ≠ b := by
  have hn : e.1 ≠ tip e := neighbor_ne _ _ _
  rcases h with h|h <;> rw [← h.1,← h.2]
  · exact hn
  exact hn.symm

theorem ends.either (h : ends e a b) (hi : Walls.incident e x) : x=a ∨ x=b := by
  rcases hi with rfl|rfl
  · exact h.imp And.left And.left
  exact h.symm.imp And.right And.right

theorem ends.equal (h : ends e a b) :
    σ e.1 = σ (tip e) ↔ σ a = σ b := by
  rcases h with h|h <;> simp [h.1,h.2,eq_comm]

theorem ends.avoid (h : ends e a b) (ha : x ≠ a) (hb : x ≠ b) : ¬Walls.incident e x :=
  fun hx => (h.either hx).elim ha hb

theorem ends.below (h : ends e a b) (hb : bend e σ τ) : σ a = σ b :=
  h.equal.mp hb.1
theorem ends.above (h : ends e a b) (hb : bend e σ τ) : τ a = τ b :=
  h.equal.mp hb.2.1

end XY.Square.Helm
