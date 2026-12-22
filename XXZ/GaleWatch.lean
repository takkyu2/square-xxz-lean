module

public import XXZ.GaleTouch

/-!
# Disjoint record sets for tests in separated cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

abbrev Times (N : ℕ) := Finset (Fin N)
abbrev MeshSet (L N : ℕ) := Fin N → Finset (Record L)

def inside (p : Layout L N) (j : p.Blocks) (T : Times N) :=
  ∀ i ∈ T, index p.t i = j.1

def watch (p : Layout L N) (j : p.Blocks) (T : Times N) : MeshSet L N :=
  fun i => if i ∈ T then incident p j else ∅

variable {j : p.Blocks} {T : Times N}

omit [NeZero N] in
theorem watch_mem : m ∈ watch p j T i ↔ i ∈ T ∧ m ∈ incident p j := by
  by_cases h : i ∈ T <;> simp [watch,h]

theorem watch_near (hh : inside p j T) (he : m ∈ watch p j T i) :
    Region.Close p j (zone p i m.1.1) := by
  obtain ⟨ht,hx⟩ := watch_mem.mp he
  rcases incident_mem.mp hx with h|h
  · rw [zone_eq.mpr ⟨hh i ht,h⟩]
    exact Dawn.self ..
  have hz : zone p i (tip m.1) = j := zone_eq.mpr ⟨hh i ht,h⟩
  rw [← hz]
  exact (Dawn.across p i m.1).swap

omit [Fintype I] in
theorem watches {x : I → p.Blocks} {T : I → Times N}
    (hv : Dawn.Separate p x) (hh : ∀ j, inside p (x j) (T j)) (i : Fin N) :
    (Set.univ : Set I).PairwiseDisjoint fun j => watch p (x j) (T j) i := by
  intro j _ k _ hn
  apply disjoint_left.mpr
  intro m hm hk
  exact hv hn ⟨_,watch_near (hh j) hm,watch_near (hh k) hk⟩

end XY.Square.Gale
