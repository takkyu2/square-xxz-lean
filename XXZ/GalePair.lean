module

public import XXZ.GaleBeat

/-!
# Adjacent-band and endpoint tests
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

variable {z d : ℕ}

def next (w : Fin z) : Fin z := if hg : w.val+1 < z then ⟨w.val+1,hg⟩ else w

theorem next_eq {w k : Fin z} (he : k.val=w.val+1) : next w = k := by
  have hh := k.isLt
  exact Fin.ext (by simp [next,show w.val+1 < z by omega,he])

def twins (h : p.t.width = z*d) (j : p.Blocks) (w k : Fin z) :=
  run h j w ∪ run h j k

variable [NeZero z]

def ends (h : p.t.width = z*d) (j : p.Blocks) (_ : Unit) := twins h j 0 (last z)

def pair (h : p.t.width = z*d) (j : p.Blocks) (w : Fin z) := twins h j w (next w)

def clear (h : p.t.width = z*d) (j : p.Blocks) (u : Story L N) :=
  ¬ (alarm p (ends h) 1 j u ∨ alarm p (pair h) 2 j u)

omit [NeZero N] [NeZero z] in
theorem twins_inside (h : p.t.width = z*d) (j : p.Blocks) (w k : Fin z) :
    inside p j (twins h j w k) :=
  fun i hi => (mem_union.mp hi).elim (run_inside h j w i) (run_inside h j k i)

omit [NeZero N] [NeZero z] in
theorem twins_size (h : p.t.width = z*d) (j : p.Blocks) (w k : Fin z) :
    (twins h j w k).card ≤ 2*d := by
  refine (card_union_le ..).trans ?_
  rw [run_card,run_card,two_mul]

end XY.Square.Gale
