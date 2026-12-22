module

public import XXZ.TideUnique

/-!
# Passages forced by separated witnesses and paid by a set of marks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : ℕ} {F : Mark L N → ℝ}

theorem Run.ceiling (h : Run n B ho u z l) (hw : Wide L N n B) (hn : 0 < n)
    (hb : 0 < B) (hf : ∀ z, 0 ≤ F z) (S : Finset (Mark L N))
    (hh : ∀ i < l, visit ho u z i ∈ S) :
    value ho u z l F ≤ ∑ x ∈ S, F x := by
  have hi : Set.InjOn (visit ho u z) (↑(range l)) := by
    intro i ha j hb' he
    rcases lt_trichotomy i j with hx|hx|hx
    · exact (h.no_return hw hn hb hx (mem_range.mp hb').le he).elim
    · exact hx
    exact (h.no_return hw hn hb hx (mem_range.mp ha).le he.symm).elim
  rw [value_sum,← sum_image hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact hh i (mem_range.mp hi)

theorem span (ho : 2 ∣ L+3) (hp : Sleet.Fits p n B)
    (he : loopAt u z = loopAt u z') (hh : ¬Region.Close p (loc p z) (loc p z')) :
    ∃ l, Run n B ho u z l := by
  obtain ⟨l,hz⟩ := Coil.reaches ho he
  have hx : hits n B (drift ho u z l) := by
    by_contra ht
    have hs : box n B (drift ho u z l) := fun d => (lt_of_not_ge
      (fun h => ht ⟨d,h⟩)).le
    apply hh
    rw [← show visit ho u z l = z' from hz,← shifted]
    exact close_bound hp hs z
  obtain ⟨l',_,hl⟩ := first hx
  exact ⟨l',hl⟩

end XY.Square.Tide
