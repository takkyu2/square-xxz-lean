module

public import XXZ.RegionLong

/-!
# Exceptional blocks and one preceding time layer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {G : p.Blocks → Component u}

def suspect (p : Layout L N) (u : Story L N) (G : p.Blocks → Component u)
    (i : p.Blocks) :=
  ¬(Captured p u i (G i) ∧ ∀ j, Close p i j → G i = G j)

def rawSet (p : Layout L N) (u : Story L N) (G : p.Blocks → Component u) :=
  univ.filter (suspect p u G)

theorem raw_out : Consensus p (rawSet p u G) u G := by
  have hh (i : p.Blocks) (hi : i ∉ rawSet p u G) :
      Captured p u i (G i) ∧ ∀ j, Close p i j → G i = G j := by
    simpa [rawSet,suspect] using hi
  exact ⟨fun i hi => (hh i hi).1,fun i j hi => (hh i hi).2 j⟩

def pad (p : Layout L N) (A : Finset p.Blocks) :=
  univ.filter fun i => i ∈ A ∨ i + arrow p none ∈ A

theorem out_pad {A : Finset p.Blocks} {i : p.Blocks} (hi : i ∉ pad p A) :
    i ∉ A ∧ i + arrow p none ∉ A := by simpa [pad] using hi

theorem close_next (p : Layout L N) (i : p.Blocks) : Close p i (i+arrow p none) := by
  simp [Close,near,arrow]

end XY.Square.Region
