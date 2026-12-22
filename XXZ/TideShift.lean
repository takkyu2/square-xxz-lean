module

public import XXZ.TideMinimum

/-!
# Integer coordinates and injectivity below a period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

open scoped Fin.CommRing

def slide (x : Fin N) (a : ℤ) := x + a • (1:Fin N)

theorem slide_add (x : Fin N) (a b : ℤ) : slide (slide x a) b = slide x (a+b) := by
  rw [slide,slide,slide,add_smul,add_assoc]

theorem slide_zero (x : Fin N) : slide x 0 = x := by simp [slide]

theorem slide_back {x y : Fin N} {b : ℤ} (h : slide x b = y) : slide y (-b) = x := by
  rw [← h,slide_add,add_neg_cancel,slide_zero]

theorem slide_fixed {x : Fin N} {b : ℤ} (h : slide x b = x) (hd : |b| < N) : b = 0 := by
  have he : b • (1:Fin N) = 0 := add_left_cancel (h.trans (add_zero x).symm)
  have hh : b.natAbs • (1:Fin N) = 0 := by
    rcases le_total 0 b with h'|h'
    · rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg h',he]
    rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos h',neg_smul,he,neg_zero]
  have hv : b.natAbs < N := by exact_mod_cast (Int.natCast_natAbs b).trans_lt hd
  rw [nsmul_eq_mul,mul_one] at hh
  have hu := congrArg Fin.val hh
  rw [Fin.val_natCast,Nat.mod_eq_of_lt hv,Fin.val_zero] at hu
  omega

theorem slide_inj {x : Fin N} {a b : ℤ} (h : slide x a = slide x b)
    (hd : |a-b| < N) : a = b :=
  sub_eq_zero.mp (slide_fixed (x:=x) (by rw [sub_eq_add_neg,← slide_add,h,slide_add,
    add_neg_cancel,slide_zero]) hd)

end XY.Square.Tide
