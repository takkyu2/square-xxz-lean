module

public import XXZ.ReelFront

/-!
# Local time coordinates in a pair of bands
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


open scoped Fin.CommRing
variable {z H r l : ℕ} [NeZero H]
  {h : p.t.width=z*H} {j k : p.Blocks} {w : Fin z}

def jump (t : Fin N) (r : ℕ) := t + (r:Fin N)
theorem jump_zero (t : Fin N) : jump t 0=t := by simp [jump]
theorem jump_succ (t : Fin N) (r : ℕ) : jump t (r+1)=jump t r+1 := by
  simp [jump,add_assoc]
theorem jump_val {t : Fin N} (hr : t.val+r < N) :
    (jump t r).val = t.val+r := by
  rw [jump,Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show r < N by omega),
    Nat.mod_eq_of_lt hr]

def clock (h : p.t.width=z*H) (j : p.Blocks) (w : Fin z) := jump (beat h j w 0)
theorem clock_zero (h : p.t.width=z*H) (j : p.Blocks) (w : Fin z) :
    clock h j w 0=beat h j w 0 := jump_zero _
theorem clock_succ (h : p.t.width=z*H) (j : p.Blocks) (w : Fin z) (r : ℕ) :
    clock h j w (r+1)=clock h j w r+1 := jump_succ _ _
omit [NeZero H] [NeZero N] in
theorem beat_val (h : p.t.width=z*H) (j : p.Blocks) (w : Fin z) (l : Fin H) :
    (beat h j w l).val = l.val+H*w.val+p.t.width*j.1.val := by
  rw [beat,tickAt,slot_val,slot_val]

end XY.Square.Reel
