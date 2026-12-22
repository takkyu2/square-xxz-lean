module

public import XXZ.RackOriginal

/-!
# Subinterval times increase strictly in the word index
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Pass

variable (d : Pass B h M u j w P)

def relative (ρ : d.Ix → Fin D) (l : d.Ix) : ℕ :=
  G*D+(slot (show G*D=G*D from rfl) (d.idx l,ρ l)).val

theorem relative_bounds (ρ : d.Ix → Fin D) (l : d.Ix) :
    G*D ≤ d.relative ρ l ∧ d.relative ρ l < 2*(G*D) := by
  unfold relative
  have := (slot (show G*D=G*D from rfl) (d.idx l,ρ l)).isLt
  omega

theorem increasing (ρ : d.Ix → Fin D) : StrictMono (d.relative ρ) := by
  intro l k hlk
  simp only [relative,slot_val,idx]
  have hh := Nat.mul_le_mul_left D (show l.val+1 ≤ k.val from hlk)
  rw [Nat.mul_succ] at hh
  have := (ρ l).isLt
  omega

theorem relative_eq (hw : w.val+1 < z) (ρ : d.Ix → Fin D) (l : d.Ix) :
    Reel.clock h j w (d.relative ρ l) = d.time l (ρ l) :=
  clock_second hw (slot (show G*D=G*D from rfl) (d.idx l,ρ l))

end Pass

end XY.Square.Spool
