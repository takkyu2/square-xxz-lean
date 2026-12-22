module

public import XXZ.RegionGrid

/-!
# Cancellation of the staggered sign across every even row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

theorem alt_sign (ho : 2 ∣ L+3) (e : Edge L) :
    Crown.sign ho (tip e) = -Crown.sign ho e.1 := by
  rw [Crown.sign,Crown.sign,shade_tip]
  exact (show ∀ z : ZMod 2, (if z+1=0 then (1:ℤ) else -1) =
    -(if z=0 then (1:ℤ) else -1) by decide) _

theorem row_sum (ho : 2 ∣ L+3) (x y : Coord L) {d : ℕ} (he : Even d) :
    ∑ j ∈ range d, (Crown.sign ho (x+j,y):ℝ) = 0 := by
  obtain ⟨r,hr⟩ := he
  subst d
  induction r with
  | zero => simp
  | succ r ih =>
    have ht : (x+((r+r+1:ℕ):Coord L),y) =
        tip (L:=L) ((x+((r+r:ℕ):Coord L),y),false) := by simp [tip,step,project,add_assoc]
    rw [show r+1+(r+1) = r+r+1+1 by omega,sum_range_succ,sum_range_succ,ih,ht,
      alt_sign,Int.cast_neg]
    simp

open scoped Fin.CommRing

theorem slot_sign (ho : 2 ∣ L+3) (q : Facet.Partition (L+3)) (he : Even q.width)
    (a : Fin q.count) (y : Coord L) :
    ∑ j, (Crown.sign ho (slot q.size (a,j),y):ℝ) = 0 := by
  let x : Coord L := slot q.size (a,0)
  refine Eq.trans ?_ (row_sum ho x y he)
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hx : slot q.size (a,j) = x+(j.val:Coord L) := by
    rw [← slot_offset q.size a j,nsmul_eq_mul,mul_one]
    rfl
  rw [hx]

end XY.Square.Region
