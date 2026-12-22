module

public import XXZ.FilmRail
public import XXZ.FilmAverage

/-!
# An auxiliary system with overlapping supports and alternating data
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


abbrev Data (n : ℕ) := Bool → Bool → Axis → Mat (Row n)
def center (z : Fin n) (i : Starts m n) := index i z
theorem inj (z : Fin n) (m : ℕ) : Function.Injective (center (m := m) z) :=
  fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))

def supply (z : Fin n) (M : Data n) (b : Bool) (i : Slots m) : Mat (Row m) :=
  ∑ s : Starts m n, if center z s = i.1 then
    insert (segment Bool s) (M (Strip.shift false s.val) b i.2) else 0

theorem supply_at (z : Fin n) (M : Data n) (b : Bool) (s : Starts m n) (a : Axis) :
    supply z M b (center z s,a) = insert (segment Bool s) (M (Strip.shift false s.val) b a) := by
  simp only [supply,(inj z m).eq_iff,sum_ite_eq',mem_univ,ite_true]

theorem supply_none (z : Fin n) (M : Data n) (b : Bool) {p : Fin m}
    (hp : p ∉ Set.range (center z)) (a : Axis) : supply z M b (p,a) = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (fun he => hp ⟨i,he⟩)

def cap (m : ℕ) (z : Fin n) (j : Weights) (K A : Data n) (b : Bool) :
    Half (Slots m) (Row m) :=
  ⟨∑ i, j i.2 • supply z K b i,fun i => root j i • supply z A b i⟩

def Tested (K A : Data n) : Prop := ∀ d b a, Certified (K d b a) (A d b a)

theorem use_pair {K A : Data n} (h : Tested K A) (z : Fin n) (b : Bool) (i : Slots m) :
    PairValid (supply z K b i) (supply z A b i) := by
  rcases i with ⟨p,a⟩
  by_cases hp : p ∈ Set.range (center z)
  · obtain ⟨s,rfl⟩ := hp
    rw [supply_at,supply_at]
    have hh := h (Strip.shift false s.val) b a
    exact PairValid.lift ⟨hh.hermitian,hh.pairPSD⟩ _
  rw [supply_none _ _ _ hp,supply_none _ _ _ hp]
  exact PairValid.zero _

theorem use_positive {K A : Data n} (h : Tested K A) (z : Fin n) (b : Bool)
    {j : Weights} (hj : ∀ a, 0 ≤ j a) (m : ℕ) :
    Lower (cap m z j K A b) (cap m z j K A b) 0 := by
  have hp (i : Slots m) := (use_pair h z b i).scale (hj i.2)
  exact sum_lower _ _ (fun i => (hp i).1) (fun i => (hp i).2)

end SquareBand.Film
