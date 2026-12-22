module

public import XXZ.IcePart

/-!
# One-step comparison in each of the three directions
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

variable {D B n : ℕ} [NeZero B] [NeZero n]

abbrev Dir := Option Bool

def unit (L N : ℕ) [NeZero N] : Dir → Mark L N
  | none => tick L N
  | some b => east L N b

def stretch (n : ℕ) : Dir → ℕ
  | none => n
  | some _ => 1

def jump (L N n : ℕ) [NeZero N] (a : Dir) := stretch n a • unit L N a

theorem stretch_pos (n : ℕ) [NeZero n] (a : Dir) : 0 < stretch n a := by
  cases a
  · exact NeZero.pos n
  exact one_pos

theorem along_axis (a : Dir) (u : Story L N) (r : Component u) (z : Mark L N) :
    part (n*B) B u r z - part (n*B) B u r (z+unit L N a) ≤
      1/((stretch n a:ℝ)*B) := by
  cases a with
  | none =>
    rw [← Nat.cast_mul]
    refine along byT.symm (fun j => flat L N j) (tick L N) ?_ u r z
    intro i j
    rw [flat_time]
    exact add_comm ..
  | some b =>
    cases b
    · rw [← Nat.cast_mul,show stretch n (some false)*B = B by simp [stretch]]
      refine along byX.symm
        (fun j => Sleet.offset L N j.1.val 0 j.2.val) (east L N false) ?_ u r z
      intro i j
      simp [byX,span,Sleet.offset]
      abel
    rw [← Nat.cast_mul,show stretch n (some true)*B = B by simp [stretch]]
    refine along byY.symm
      (fun j => Sleet.offset L N j.1.val j.2.val 0) (east L N true) ?_ u r z
    intro i j
    simp [byY,span,Sleet.offset]

end XY.Square.Ice
