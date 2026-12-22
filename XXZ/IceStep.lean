module

public import XXZ.IceBand

/-!
# The three nearest-neighbor steps of the block grid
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

open scoped Fin.CommRing

def arrow (p : Layout L N) : Dir → p.Blocks
  | none => (1,0,0)
  | some false => (0,1,0)
  | some true => (0,0,1)

theorem pin_sum (p : Layout L N) (i j : p.Blocks) :
    pin p (i+j) = pin p i + pin p j := by
  exact Prod.ext (slot_add p.t.size _ _ _).symm
    (Prod.ext (slot_add p.x.size _ _ _).symm (slot_add p.y.size _ _ _).symm)

theorem pin_one (p : Facet.Partition N) :
    slot p.size (1,0) = p.width • (1:Fin N) := by
  have hh := (slot p.size (1,0)).isLt
  rw [slot_val,Fin.val_zero,zero_add,Facet.next_val p.even,mul_one] at hh
  apply Fin.ext
  rw [slot_val,Fin.val_zero,zero_add,Facet.next_val p.even,mul_one,nsmul_eq_mul,mul_one,
    Fin.val_natCast,Nat.mod_eq_of_lt hh]

theorem pin_zero (p : Facet.Partition N) : slot p.size (0,0) = 0 := by
  apply Fin.ext
  simp [slot_val]

theorem pin_arrow {n B : ℕ} {p : Layout L N} (hp : Fits p n B) (a : Dir) :
    pin p (arrow p a) = B • jump L N n a := by
  cases a with
  | none =>
    change (slot p.t.size (1,0),slot p.x.size (0,0),slot p.y.size (0,0)) = _
    rw [pin_one,pin_zero,pin_zero,hp.time,mul_comm n B]
    simp [jump,stretch,unit,tick,mul_smul]
    rfl
  | some j =>
    cases j
    · change (slot p.t.size (0,0),slot p.x.size (1,0),slot p.y.size (0,0)) = _
      rw [pin_zero,pin_one,pin_zero,hp.x]
      simp [jump,stretch,unit,Sleet.east,step,project]; rfl
    change (slot p.t.size (0,0),slot p.x.size (0,0),slot p.y.size (1,0)) = _
    rw [pin_zero,pin_zero,pin_one,hp.y]
    simp [jump,stretch,unit,Sleet.east,step,project]; rfl

end XY.Square.Ice
