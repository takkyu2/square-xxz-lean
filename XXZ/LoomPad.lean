module

public import XXZ.LoomRange

/-!
# Extending the alphabet by null letters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Bundle

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable {β : Type} [Fintype β] {n : ℕ}


def extend (β : Type) [Fintype β] : Bundle (α ⊕ β) I where
  S := p.S
  M := Sum.elim (fun x => Sum.elim (p.M x) (fun _ => 0)) (fun _ _ => 0)
  R := Sum.elim p.R (fun _ => 0)
  herm := p.herm
  symm := by rintro (x|x) (y|y); exact p.symm x y; all_goals simp
  pos := by rintro (x|x); exact p.pos x; exact PosSemidef.zero

omit [DecidableEq I] in
theorem extendLeft (x : α) : (p.extend β).L (.inl x) = p.L x := rfl

omit [DecidableEq I] in
theorem extendNull (x : β) : (p.extend β).L (.inr x) = 0 := by simp [L,extend]

omit [DecidableEq I] in
theorem extendD (x : α) : (p.extend β).D (.inl x) = p.D x := by
  simp [D,subtracted,Fintype.sum_sum_type,L,extend]

omit [DecidableEq I] in
theorem extendZero (x : β) : (p.extend β).D (.inr x) = 0 := by
  simp [D,subtracted,extend]

omit [DecidableEq I] in
theorem extendMass : (p.extend β).m = p.m := by
  simp [m,Fintype.sum_sum_type,extendLeft,extendD,extendNull]

omit [DecidableEq I] in
theorem extendNorm : (p.extend β).Z = p.Z := by
  simp [Z,Fintype.sum_sum_type,extendLeft,extendMass,extendNull]
  rfl

omit [DecidableEq I] in
theorem extendReady (g : p.Ready) : (p.extend β).Ready := by
  refine ⟨?_,by rw [extendMass]; exact g.2⟩
  rintro (x|y)
  · rw [extendD]; exact g.1 _
  rw [extendZero]; exact PosSemidef.zero

variable (b : α → ℕ → ℤ) (d : β → ℕ → ℤ)

omit [DecidableEq I] in
theorem extendAllowed {h} (g : p.Allowed b h)
    (hd : ∀ x i, d x i = 0 ∨ d x i = 1) (hc : ∀ x i, h < i → d x i = 0) :
    (p.extend β).Allowed (Sum.elim b d) h := by
  constructor
  · rintro (x|y)
    · exact g.digit x
    exact hd y
  · rintro (x|y)
    · exact g.cut x
    exact hc y
  · rintro (x|y)
    · exact g.hard x
    exact fun hn => False.elim (hn rfl)
  rintro (x|x) (y|y)
  · exact g.side x y
  all_goals exact fun hn => False.elim (hn rfl)

omit [DecidableEq I] in
theorem extendColumn (k) : (p.extend β).column (Sum.elim b d) k = p.column b k := by
  simp [column,Fintype.sum_sum_type,extendLeft,extendNull]
  rfl

omit [DecidableEq I] in
theorem extendPopulation (h) :
    (p.extend β).population (Sum.elim b d) h = p.population b h := by
  simp only [population,extendColumn]

end XY.Square.Weld.Bundle
