module

public import XXZ.SleetReach

/-!
# Origins and offsets of rectangular panels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

open scoped Fin.CommRing

variable {m n r d b c : ℕ}

def panel (ht : N=m*d) (hx : L+3=n*b) (hy : L+3=r*c) :
    Facet.Grid m n r × Facet.Grid d b c ≃ Mark L N where
  toFun z := (slot ht (z.1.1,z.2.1),slot hx (z.1.2.1,z.2.2.1),slot hy (z.1.2.2,z.2.2.2))
  invFun u := (((slot ht).symm u.1 |>.1,(slot hx).symm u.2.1 |>.1,(slot hy).symm u.2.2 |>.1),
    ((slot ht).symm u.1 |>.2,(slot hx).symm u.2.1 |>.2,(slot hy).symm u.2.2 |>.2))
  left_inv z := by simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv u := by
    refine Prod.ext ((slot ht).apply_symm_apply _) (Prod.ext ?_ ?_)
    · exact (slot hx).apply_symm_apply _
    exact (slot hy).apply_symm_apply _

theorem slot_offset [NeZero d] (h : N=m*d) (i : Fin m) (j : Fin d) :
    slot h (i,0) + j.val • (1:Fin N) = slot h (i,j) := by
  have he := (slot h (i,j)).isLt
  rw [slot_val] at he
  apply Fin.ext
  rw [Fin.val_add,slot_val,slot_val,Fin.val_zero,zero_add,nsmul_eq_mul,mul_one,
    Fin.val_natCast,Nat.mod_eq_of_lt (show j.val < N by omega),Nat.mod_eq_of_lt (by omega),add_comm]

def pin (p : Layout L N) (i : p.Blocks) := p.pos i 0

def span (L N : ℕ) [NeZero N] (j : Facet.Grid d b c) :=
  offset L N j.1.val j.2.1.val j.2.2.val

theorem pin_add (p : Layout L N) (i : p.Blocks) (j : p.Inner) :
    pin p i + span L N j = p.pos i j := by
  rw [pin,span,offset_eq]
  refine Prod.ext (slot_offset p.t.size _ _) (Prod.ext ?_ ?_)
  · change slot p.x.size (i.2.1,0) + (j.2.1.val : Fin (L+3)) = _
    rw [← mul_one (j.2.1.val : Fin (L+3)),← nsmul_eq_mul]
    exact slot_offset _ _ _
  change slot p.y.size (i.2.2,0) + (j.2.2.val : Fin (L+3)) = _
  rw [← mul_one (j.2.2.val : Fin (L+3)),← nsmul_eq_mul]
  exact slot_offset _ _ _

end XY.Square.Sleet
