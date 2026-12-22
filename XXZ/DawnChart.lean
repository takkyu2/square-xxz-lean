module

public import XXZ.DawnMix

/-!
# Binary inspection trees and their orientations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

/-- A key for an admissible list of inspected cells, before any record is read. -/
structure Chart (b p : Layout L N) (K : Type) where
  ok : p.Blocks → K → Prop
  cells : p.Blocks → K → Finset b.Blocks

variable {b : Layout L N}

def face (h : Split p q) (d : Split q r) (i : r.Blocks) (key : Bool → Place × J)
    (z : Bool) := offset h d i (key z).1

def Chart.grow (B : Chart b p J) (h : Split p q) (d : Split q r) :
    Chart b r (Bool → Place × J) where
  ok i key := (∀ z, Inside h d (face h d i key z) i ∧ B.ok (face h d i key z) (key z).2) ∧
    ¬meet p (face h d i key false) (face h d i key true)
  cells i key := B.cells (face h d i key false) (key false).2 ∪
    B.cells (face h d i key true) (key true).2

structure Samples (B : Chart b p J) (l : ℕ) : Prop where
  card : ∀ {i k}, B.ok i k → (B.cells i k).card = l
  apart : ∀ {i j k k'}, B.ok i k → B.ok j k' → ¬meet p i j →
    Disjoint (B.cells i k) (B.cells j k')
  select : ∀ (u : Story L N) (a : Component u) (i : p.Blocks), Spans p u a i →
    ∃ k, B.ok i k ∧ ∀ j ∈ B.cells i k, Spans b u a j

def seed (b : Layout L N) : Chart b b Unit := ⟨fun _ _ => True,fun i _ => {i}⟩

theorem samples_seed (b : Layout L N) : Samples (seed b) 1 := by
  constructor
  · intro i k _
    exact card_singleton i
  · intro i j k k' _ _ hn
    exact disjoint_singleton.mpr (fun h => hn (h ▸ meet_self ..))
  intro u a i hs
  exact ⟨(),trivial,by simp [seed,hs]⟩

end XY.Square.Dawn
