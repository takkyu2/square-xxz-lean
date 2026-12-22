module

public import XXZ.PierSound

/-!
# An even matching on the horizontal rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def left (x : Site L) := 2 ∣ x.1.val

theorem flip (ho : 2 ∣ L+3) (x : Site L) :
    left (tip (x,false)) ↔ ¬left x := by
  have ht : tip (x,false) = (x.1+1,x.2) := by ext <;> simp [tip,project,XY.step]
  rw [ht,left,left]
  have : Fact (1 < L+3) := ⟨by omega⟩
  have hv : (1 : Coord L).val = 1 := ZMod.val_one _
  rw [ZMod.val_add,hv]
  have h := ZMod.val_lt x.1
  by_cases he : x.1.val+1 < L+3
  · rw [Nat.mod_eq_of_lt he]; omega
  rw [show x.1.val+1 = L+3 by omega,Nat.mod_self]
  omega

theorem neighbors_sum (ho : 2 ∣ L+3) (f : Site L → ℝ) :
    (∑ x, if left x then f x + f (tip (x,false)) else 0) = ∑ x, f x := by
  have he : ∑ x, (if left x then f (tip (x,false)) else 0) =
      ∑ x, (if left x then 0 else f x) := by
    rw [← Equiv.sum_comp (Equiv.addRight (project L (XY.step false)))
      (fun x => if left x then 0 else f x)]
    refine sum_congr rfl fun x _ => ?_
    change (if left x then f (tip (x,false)) else 0) =
      if left (tip (x,false)) then 0 else f (tip (x,false))
    simp only [flip ho,ite_not]
  calc
    _ = ∑ x, ((if left x then f x else 0) + if left x then f (tip (x,false)) else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib,he,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp

end XY.Square.Pier
