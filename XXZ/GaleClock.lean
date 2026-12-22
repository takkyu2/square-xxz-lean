module

public import XXZ.GaleConst

/-!
# Temporal indexing including the final step of a band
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

variable {z d : ℕ} [NeZero d]

def timeAt (h : p.t.width=z*d) (j : p.Blocks) (w : Fin z) (k : ℕ) :=
  if a : k < d then beat h j w ⟨k,a⟩ else beat h j w (last d) + 1

variable {h : p.t.width=z*d} {j : p.Blocks} {w k : Fin z}

theorem time_zero (h : p.t.width=z*d) (j : p.Blocks) (w : Fin z) :
    timeAt h j w 0 = beat h j w 0 := by
  rw [timeAt,dite_eq_left (NeZero.pos d)]
  rfl

theorem time_end (h : p.t.width=z*d) (j : p.Blocks) (w : Fin z) :
    timeAt h j w d = beat h j w (last d) + 1 := dite_eq_right (lt_irrefl _)

theorem time_next (h : p.t.width=z*d) (j : p.Blocks) (hk : k.val = w.val+1) :
    timeAt h j w d = timeAt h j k 0 := by
  rw [time_end,time_zero,beat_next h j hk (last_end d)]

theorem time_succ (h : p.t.width=z*d) (j : p.Blocks) (w : Fin z) (i : Fin d) :
    timeAt h j w (i.val+1) = beat h j w i + 1 := by
  rw [timeAt]
  split
  · exact beat_succ h j w rfl
  have hi := last_end d
  rw [show i = last d from Fin.ext (by omega)]

end XY.Square.Gale
