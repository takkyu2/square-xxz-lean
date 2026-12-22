module

public import XXZ.RegionPaint

/-!
# The neighborhood of a block and a distant time layer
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

def near {k : ℕ} [NeZero k] (i j : Fin k) := i = j ∨ i+1 = j ∨ j+1 = i

def Close (p : Layout L N) (i j : p.Blocks) :=
  near i.1 j.1 ∧ near i.2.1 j.2.1 ∧ near i.2.2 j.2.2

theorem Close.swap {i j : p.Blocks} (h : Close p i j) : Close p j i := by
  simp only [Close,near] at *
  tauto

def Captured (p : Layout L N) (u : Story L N) (i : p.Blocks) (r : Component u) :=
  ∀ x y : Mark L N, loc p x = i → loopAt u x = loopAt u y → ¬Close p i (loc p y) →
    atMark u x = r

theorem escape {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) : ∃ j, ¬near i j := by
  let t : Finset (Fin k) := {i,i+1,i-1}
  have hh : t.card < (univ : Finset (Fin k)).card := by
    have ha : t.card ≤ 3 := le_trans (card_insert_le ..) (Nat.succ_le_succ (by
      exact le_trans (card_insert_le ..) (by simp)))
    simpa using ha.trans_lt (show 3 < k by omega)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨j,fun h => hj ?_⟩
  rcases h with h|h|h
  · simp [t,h]
  · simp [t,← h]
  have : j = i-1 := eq_sub_iff_add_eq.mpr h
  simp [t,this]

end XY.Square.Region
