module

public import XXZ.IceWeight

/-!
# Staggered component frequencies at arbitrary origins
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {m e : ℝ} {D B n : ℕ}

def atMark (u : Story L N) (z : Mark L N) := node u z.1 z.2

def box (D B : ℕ) (u : Story L N) (z : Mark L N) (j : Facet.Grid D B B) :=
  atMark u (z + span L N j)

def shifted (p : Layout L N) (z : Mark L N) (u : Story L N) (i : p.Blocks) (j : p.Inner) :=
  atMark u (p.pos i j + z)

def bad (D B : ℕ) [NeZero D] [NeZero B] (m e : ℝ) (z : Mark L N) (u : Story L N) :=
  ¬Dominant m e (box D B u z)

theorem view_spin (p : Layout L N) (z : Mark L N) (u : Story L N)
    (f : Component u → Bool) (i : p.Blocks) :
    p.view i (paint p.parity (spin z (color u f))) = f ∘ shifted p z u i := by
  funext j
  simp only [Layout.view,paint,Equiv.coe_fn_mk,dye_dye]
  rfl

theorem shift_bad [NeZero B] [NeZero n] (p : Layout L N) (z : Mark L N) (u : Story L N) (i : p.Blocks)
    (hp : Fits p n B) : (¬Dominant m e (shifted p z u i)) ↔ bad (n*B) B m e (pin p i+z) u := by
  unfold shifted bad
  simp_rw [← pin_add,add_right_comm (pin p i) (span L N _) z]
  rcases p with ⟨⟨_,d,_,_⟩,⟨_,x,_,_⟩,⟨_,y,_,_⟩⟩
  rcases hp with ⟨hd,hx,hy⟩
  change d = n*B at hd
  change x = B at hx
  change y = B at hy
  subst d x y
  rfl

end XY.Square.Ice
