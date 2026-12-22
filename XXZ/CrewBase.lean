module

public import XXZ.BuoyFinish

/-!
# One new record per prescribed family of permitted ticks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

abbrev Ticket (L N : ℕ) := Record L × Finset (Fin N)

def apart (J : Finset (Ticket L N)) :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ i ∈ a.2, i ∈ b.2 → a.1=b.1 → a=b

def fresh (u : Story L N) (J : Finset (Ticket L N)) :=
  ∀ a ∈ J, ∀ i ∈ a.2, u i ≠ some a.1

structure Fill (u : Story L N) (J : Finset (Ticket L N)) (v : Story L N) : Prop where
  keeps : ∀ i m, u i=some m → v i=some m
  only : ∀ i, u i ≠ v i → ∃ a ∈ J, i ∈ a.2 ∧ v i=some a.1
  once : ∀ a ∈ J, ∃! i, i ∈ a.2 ∧ v i=some a.1

variable {J : Finset (Ticket L N)} {a : Ticket L N}

theorem Fill.origin (h : Fill u J v) (hi : u i ≠ v i) : u i = none := by
  cases he : u i with
  | none => rfl
  | some m => exact (hi (he.trans (h.keeps _ _ he).symm)).elim

theorem Fill.zero (u : Story L N) : Fill u ∅ u :=
  ⟨fun _ _ => id,fun _ hi => (hi rfl).elim,by simp⟩

end XY.Square.Crew
