module

public import XXZ.DawnUp

/-!
# Testing connectivity with a coloring on either side of a cut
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

theorem self (p : Layout L N) (i : p.Blocks) : Close p i i :=
  ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩

theorem through (p : Layout L N) (i : Fin N) (x : Site L) :
    Close p (zone p i x) (zone p (i+1) x) := by
  rcases zone_time p i x with h|h <;> rw [h]
  · exact self _ _
  exact close_next _ _

theorem across (p : Layout L N) (i : Fin N) (e : Edge L) :
    Close p (zone p i e.1) (zone p i (tip e)) := by
  rcases zone_edge p i e with h|h <;> rw [h]
  · exact self _ _
  cases e with | mk x b => cases b <;> simp [Region.Close,Region.near,arrow]

theorem valid_cut (p : Layout L N) (u : Story L N) (v : Film L N)
    (h : ∀ {i j : Fin N} {x y : Site L}, node u i x = node u j y →
      Close p (zone p i x) (zone p j y) → v i x = v j y) : Crown.Valid u v := by
  intro i
  have he (w : Film L N) (hw : Crown.Valid u w) := hw i
  cases hh : u i with
  | none =>
    simp only [hh,Paired] at he
    exact funext fun x => h ((nodes u).mpr fun w hw => congrFun (he w hw) x) (through ..)
  | some m =>
    obtain ⟨e,b⟩ := m
    simp only [hh,Paired] at he
    refine ⟨h ((nodes u).mpr fun w hw => (he w hw).1) (across p i e),
      h ((nodes u).mpr fun w hw => (he w hw).2.1) (across p (i+1) e),?_⟩
    cases b
    · exact funext fun x => h ((nodes u).mpr fun w hw => congrFun (he w hw).2.2 x) (through ..)
    exact fun x hx => h ((nodes u).mpr fun w hw => (he w hw).2.2 x hx) (through ..)

end XY.Square.Dawn
