module

public import XXZ.RegionBare

/-!
# Compatible prescriptions on loops that meet regular blocks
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

variable {A : Finset p.Blocks} {G : p.Blocks → Component u}

def loc (p : Layout L N) (z : Mark L N) := zone p z.1 z.2

def Requests (p : Layout L N) (A : Finset p.Blocks) (u : Story L N)
    (r : Component (turns u)) (i : p.Blocks) :=
  i ∉ A ∧ ∃ z, loc p z = i ∧ loopAt u z = r

structure Consistent (ho : 2 ∣ L+3) (p : Layout L N) (A : Finset p.Blocks)
    (u : Story L N) (G : p.Blocks → Component u) : Prop where
  agree : ∀ r i j, Requests p A u r i → Requests p A u r j → G i = G j
  long : ∀ r i, Requests p A u r i → winding ho (turns u) r 0 ≠ 0 → G i = parent u r

theorem Consistent.choose (h : Consistent ho p A u G) (r : Component (turns u)) :
    ∃ z : Component u, (∀ i, Requests p A u r i → z = G i) ∧
      (winding ho (turns u) r 0 ≠ 0 → z = parent u r) := by
  by_cases he : ∃ i, Requests p A u r i
  · obtain ⟨i,hi⟩ := he
    exact ⟨G i,fun j hj => h.agree r i j hi hj,h.long r i hi⟩
  exact ⟨parent u r,fun i hi => (he ⟨i,hi⟩).elim,fun _ => rfl⟩

def Prescribed (p : Layout L N) (A : Finset p.Blocks)
    (u : Story L N) (G : p.Blocks → Component u) (f : Component u → Bool) (v : Film L N) :=
  ∀ i x, zone p i x ∉ A → v i x = f (G (zone p i x))

end XY.Square.Region
