module

public import XXZ.FerryForce

/-!
# Separating the target loops and the dominant components used as endpoints
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sail

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {T : Finset (Brook.Loop u)} {I : Finset M.p.Blocks}

def pool (M : Board L N) (u : Story L N) (T : Finset (Brook.Loop u))
    (I : Finset M.p.Blocks) (z : Mark L N) :=
  loopAt u z ∈ T ∧ loc M.p z ∈ I

structure Room (M : Board L N) (u : Story L N) (T : Finset (Brook.Loop u))
    (I : Finset M.p.Blocks) : Prop where
  clean : ∀ i ∈ I, ¬M.trouble u i
  apart : ∀ l ∈ T, ∀ i ∈ I, Region.parent u l ≠ M.owner u i

def Admissible (M : Board L N) (u : Story L N) (P : Mark L N → Prop) :=
  ∀ z, P z → ¬M.trouble u (loc M.p z) ∧ atMark u z ≠ M.owner u (loc M.p z)

theorem Room.admissible (h : Room M u T I) : Admissible M u (pool M u T I) :=
  fun _ hp => ⟨h.clean _ hp.2,h.apart _ hp.1 _ hp.2⟩

def Echo (M : Board L N) (u v : Story L N) (l : Brook.Loop u) (l' : Brook.Loop v) :=
  (∀ x, loopAt u x = l → ∃ y, loopAt v y = l' ∧
      Region.Close M.q (loc M.q x) (loc M.q y)) ∧
    ∀ x, loopAt u (0,x) = l → loopAt v (0,x) = l'

def Possible (M : Board L N) (u : Story L N) (T : Finset (Brook.Loop u))
    (v : Story L N) (T' : Finset (Brook.Loop v)) :=
  T'.card ≤ T.card ∧ ∀ l' ∈ T', ∃ l ∈ T, Echo M u v l l'

end XY.Square.Sail
