module

public import XXZ.IceShift

/-!
# Shift actions on complete records and their colorings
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

theorem slide_back (a : Site L) (l : Letter L) :
    slideLetter (-a) (slideLetter a l) = l := by
  cases l <;> simp [slideLetter,slideEdge]

def roll (z : Mark L N) : Equiv.Perm (Story L N) where
  toFun u i := slideLetter z.2 (u (i+z.1))
  invFun u i := slideLetter (-z.2) (u (i-z.1))
  left_inv u := by funext i; simp [slide_back]
  right_inv u := by
    funext i
    simp only [add_sub_cancel_right]
    simpa using slide_back (-z.2) (u i)

def spin (z : Mark L N) : Equiv.Perm (Film L N) where
  toFun v i := pull z.2 (v (i+z.1))
  invFun v i := (pull z.2).symm (v (i-z.1))
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem legal (z : Mark L N) (u : Story L N) (v : Film L N) :
    Crown.Valid (roll z u) (spin z v) ↔ Crown.Valid u v := by
  simp only [Crown.Valid,roll,spin,Equiv.coe_fn_mk,add_right_comm _ (1:Fin N) z.1,paired_slide]
  constructor
  · intro h i; simpa only [sub_add_cancel] using h (i-z.1)
  exact fun h i => h (i+z.1)

theorem rolled_price (t K β : ℝ) (z : Mark L N) (u : Story L N) :
    Crown.price t K β (roll z u) = Crown.price t K β u := by
  have hm (l : Letter L) : Crown.mass t K β (slideLetter z.2 l) = Crown.mass t K β l := by
    cases l <;> rfl
  simp only [Crown.price,roll,Equiv.coe_fn_mk,hm]
  exact Equiv.prod_comp (Equiv.addRight z.1) (fun i => Crown.mass t K β (u i))

end XY.Square.Ice
