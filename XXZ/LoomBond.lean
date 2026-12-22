module

public import XXZ.LoomMove

/-!
# Two-sided sums over the middle columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)


variable {A : Type} [Fintype A] {b : α → ℕ → ℤ} {k : ℕ} {f g : A → α} {x : ℝ}

theorem vertical (hf : Function.Injective f) (hg : Function.Injective g)
    (hm : ∀ i, VShift b k (f i) (g i))
    (hx : x ≤ 2 * ∑ i : A, midV p (f i) (g i)) :
    p.Bond (n:=2) b (Bundle.bulkV k) x := by
  refine p.of_pairs b (a:=threeRows f) (d:=threeRows g) (z:=univ)
    (three_inj hf).injOn (three_inj hg).injOn (fun i _ => ⟨rfl,rfl⟩)
    (fun i _ => vertical_move hm i) ?_
  simpa only [Fintype.sum_prod_type,threeRows,three_sum] using hx

theorem horizontal (hf : Function.Injective f) (hg : Function.Injective g)
    (hm : ∀ i, HShift b k (f i) (g i))
    (hx : x ≤ 2 * ∑ i : A, ∑ j : A, midH p (f i) (g j) (g i) (f j)) :
    p.Bond (n:=3) b (Bundle.bulkH k) x := by
  refine p.of_pairs b (a:=fourRows f g) (d:=fourRows g f) (z:=univ)
    (four_inj hf hg).injOn (four_inj hg hf).injOn (fun i _ => ⟨rfl,rfl⟩)
    (fun i _ => horizontal_move hm i) ?_
  simpa only [Fintype.sum_prod_type,fourRows,four_sum] using hx

end XY.Square.Weld.Loom
