module

public import XXZ.HarborAll

/-!
# A reserve depending on the complete set of turns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

def weak (D : Mask L N) := ∀ z ∈ D, z.2.2 = false

variable {D : Mask L N}

omit [NeZero N] in
theorem turn_eq (h : weak D) (u : Story L N) : Region.turns (rub D u) = Region.turns u := by
  funext i
  simp only [Region.turns,Function.comp_apply,rub]
  split
  · rename_i he
    obtain ⟨m,hm,hd⟩ := he
    have hv : m.2 = false := h _ hd
    simp [hm,Region.plain,hv]
  rfl

theorem rub_valid (h : weak D) {f : Film L N} (hv : Crown.Valid u f) :
    Crown.Valid (rub D u) f := by
  intro i
  have hi := hv i
  rw [rub]
  split
  · rename_i he
    obtain ⟨m,hm,hd⟩ := he
    have hz : m.2 = false := h _ hd
    rw [hm,Paired,hz,ite_eq_right (by decide : false ≠ true)] at hi
    exact hi.2.2
  exact hi

theorem preserved (h : weak D) {x y : Mark L N}
    (he : atMark (rub D u) x = atMark (rub D u) y) : atMark u x = atMark u y :=
  (nodes u).mpr fun v hv => (nodes (rub D u)).mp he v (rub_valid h hv)

def base (f : Story L N → Mask L N) (u : Story L N) := rub (f (Region.turns u)) u

omit [NeZero N] in
theorem base_iff {f : Story L N → Mask L N} (h : ∀ u, weak (f u)) :
    base f u = v ↔ rub (f (Region.turns v)) u = v := by
  constructor
  · intro he
    have hh : Region.turns v = Region.turns u := by rw [← he]; exact turn_eq (h _) u
    rw [hh]
    exact he
  intro he
  have hh : Region.turns v = Region.turns u := by rw [← he]; exact turn_eq (h _) u
  rw [base,← hh]
  exact he

end XY.Square.Harbor
