module

public import XXZ.KnotFrame

/-!
# Neither boundary of a replacement belongs to an interior
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Knot

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Spool

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {B H z : ℕ} [NeZero H] {h : p.t.width=z*H} {w : Fin z}
  {j k : p.Blocks} {A : Finset p.Blocks} {e : Edge L} {x y : Site L}
  {r l : ℕ} {φ ψ : Film L N}

theorem before (ha : interior B h A w i x) : acts B h A w i x := by
  obtain ⟨j,hj,r,_,hr,he,hx⟩ := ha
  exact ⟨j,hj,r,hr,he,hx⟩

theorem after (ha : interior B h A w (i+1) x) : acts B h A w i x := by
  obtain ⟨j,hj,(_|r),hp,hr,he,hx⟩ := ha
  · omega
  rw [clock_succ] at he
  exact ⟨j,hj,r,by omega,add_right_cancel he,hx⟩

theorem Patch.start (d : Patch B h A w u v) (hj : j ∈ A) (hx : x ∈ Loft.area p j B) :
    ¬ interior B h A w (Reel.clock h j w 0) x := by
  rintro ⟨k,hk,l,hp,hl,he,hy⟩
  have := (d.uniq _ hk _ hj _ hl 0 (by omega) he x hy hx).2
  omega

theorem Patch.final (d : Patch B h A w u v) (hj : j ∈ A) (hx : x ∈ Loft.area p j B) :
    ¬ interior B h A w (Reel.clock h j w (2*H)) x := by
  rintro ⟨k,hk,(_|l),hp,hl,he,hy⟩
  · omega
  have : 0 < H := NeZero.pos _
  rw [show 2*H=2*H-1+1 by omega,clock_succ,clock_succ] at he
  have := (d.uniq _ hk _ hj l (by omega) (2*H-1) (by omega) (add_right_cancel he) x hy hx).2
  omega

end XY.Square.Knot
