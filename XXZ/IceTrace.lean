module

public import XXZ.IceCourse

/-!
# Overlap bound between consecutive sub-box translations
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

variable {B n q r : ℕ} [NeZero B] [NeZero n] [NeZero q]

theorem layers (a : Dir) (k : ℕ) (u : Story L N) (i : Component u) (z : Mark L N) :
    part (n*B) B u i z - part (n*B) B u i (z+k • unit L N a) ≤
      k/((stretch n a:ℝ)*B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_div]
    exact le_trans (by rw [sub_add_sub_cancel])
      (add_le_add ih (along_axis a u i (z+k • unit L N a)))

theorem section_drop (h : B = q*r) (a : Dir) (u : Story L N) (i : Component u)
    (z : Mark L N) :
    part (n*B) B u i z - part (n*B) B u i (z+r • jump L N n a) ≤ 1/(q:ℝ) := by
  rw [jump,← mul_smul]
  refine (layers a (r*stretch n a) u i z).trans (le_of_eq ?_)
  have hx : 0 < (stretch n a:ℝ) := by exact_mod_cast stretch_pos n a
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [Nat.cast_mul,div_eq_div_iff (by positivity) (by positivity),h,Nat.cast_mul]
  ring

end XY.Square.Ice
