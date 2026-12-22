module

public import XXZ.ReelPair

/-!
# Injectivity and localization of active clocks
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

theorem clock_inj (hw : w.val+1 < z) (hr : r < 2*H) (hl : l < 2*H)
    (he : clock h j w r = clock h j w l) : r=l := by
  have := congrArg Fin.val he
  rw [clock_val hw hr,clock_val hw hl] at this
  omega

theorem clock_ne (hw : w.val+1 < z) (hr : r < 2*H) (hp : 0 < r) :
    clock h j w r ≠ 0 := by
  intro he
  have := clock_val (h:=h) (j:=j) hw hr
  rw [he,Fin.val_zero] at this
  omega

theorem clock_in (hw : w.val+1 < z) (hr : r < 2*H) :
    clock h j w r ∈ Gale.pair h j w := by
  by_cases ha : r < H
  · have he : clock h j w r=beat h j w ⟨r,ha⟩ := clock_first (h:=h) (j:=j) hw ⟨r,ha⟩
    rw [he];exact mem_union_left _ (beat_mem ..)
  let b : Fin H := ⟨r-H,by omega⟩
  have he := clock_second hw (j:=j) (h:=h) b
  rw [show H+b.val=r by change H+(r-H)=r;omega] at he
  rw [he]
  exact mem_union_right _ (beat_mem ..)

theorem clock_index (hw : w.val+1 < z) (hr : r < 2*H) :
    index p.t (clock h j w r)=j.1 :=
  twins_inside h j w (Gale.next w) _ (clock_in hw hr)

end XY.Square.Reel
