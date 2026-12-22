module

public import XXZ.KnotChoose

/-!
# Pasting the unique local colors at interior marks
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

def paste (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (φ : Film L N) (C : Paint p) : Film L N := fun i x =>
  if ht : interior B h A w i x then C ht.choose ht.choose_spec.2.choose x else φ i x

variable {C : Paint p}

theorem pastes (ha : ¬interior B h A w i x) : paste B h A w φ C i x = φ i x :=
  dite_eq_right ha

theorem Patch.mid (d : Patch B h A w u v) (hj : j ∈ A) (hp : 0 < r) (hr : r < 2*H)
    (hx : x ∈ Loft.area p j B) :
    paste B h A w φ C (Reel.clock h j w r) x = C j r x := by
  have ht : interior B h A w (Reel.clock h j w r) x := ⟨j,hj,r,hp,hr,rfl,hx⟩
  rw [paste,dite_eq_left ht]
  obtain ⟨_,hl,he,hy⟩ := ht.choose_spec.2.choose_spec
  obtain ⟨h₁,h₂⟩ := d.uniq _ ht.choose_spec.1 _ hj _ hl r hr he x hy hx
  exact congrArg₂ (fun j r => C j r x) h₁ h₂

end XY.Square.Knot
