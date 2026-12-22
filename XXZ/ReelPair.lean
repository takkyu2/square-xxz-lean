module

public import XXZ.ReelClock

/-!
# The two bands do not wrap in their interiors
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

theorem next_val (hw : w.val+1 < z) : (Gale.next w).val=w.val+1 := by
  simp [Gale.next,hw]

theorem clock_val (hw : w.val+1 < z) (hr : r < 2*H) :
    (clock h j w r).val = (beat h j w 0).val+r := by
  have hx := (beat h j (Gale.next w) (Gale.last H)).isLt
  have he := last_end H
  rw [beat_val,next_val hw,mul_add,mul_one] at hx
  exact jump_val (by rw [beat_val,Fin.val_zero];omega)

theorem clock_first (hw : w.val+1 < z) (b : Fin H) :
    clock h j w b.val = beat h j w b := by
  apply Fin.ext
  rw [clock_val hw (by omega),beat_val,beat_val,Fin.val_zero]
  omega

theorem clock_second (hw : w.val+1 < z) (b : Fin H) :
    clock h j w (H+b.val) = beat h j (Gale.next w) b := by
  apply Fin.ext
  rw [clock_val hw (by omega),beat_val,beat_val,Fin.val_zero,next_val hw,mul_add,mul_one]
  omega

end XY.Square.Reel
