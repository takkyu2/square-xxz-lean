module

public import XXZ.LoomPieces

/-!
# The exact diagonal block of the transfer operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

abbrev Site := Fin 89
abbrev V := Fin 19

structure Board where
  bits : ℕ → ℕ
  right : ℕ → Rows
  left : ℕ → Rows
  jump : ℕ → ℕ → Rows

namespace Board
variable (p : Board)

def M (i j : ℕ) := link 19 (p.jump i j)
def R (i : ℕ) := block 19 50 (p.right i)
def L (i : ℕ) := block 19 50 (p.left i)

def total (i : ℕ) : ZM 19 := ∑ j : Site, p.M i j * p.L j * p.M j i

def D (i : ℕ) := ((2:ℤ)^64) • p.R i - p.total i

def collect (i : ℕ) : Rows := finish 144 19 (combine 19 89 fun j =>
  transfer 19 (p.jump i j) (p.left j) (p.jump j i))

def agree (i : ℕ) := Test.each 89 fun j =>
  (p.left j).length == 19 && matching 19 (p.jump i j) (p.jump j i)

theorem agrees {i : ℕ} (h : p.agree i) (j : Site) :
    (p.left j).length = 19 ∧ matching 19 (p.jump i j) (p.jump j i) = true := by
  simpa only [Bool.and_eq_true,beq_iff_eq] using Test.each_iff.mp h j

theorem collect_eq {i : ℕ} (h : p.agree i) :
    block 19 144 (p.collect i) = p.total i := by
  have hj (j : Site) := transfer_ok (by decide : 0 < 19) (by decide)
    (p.agrees h j).1 (p.agrees h j).2
  have ht := combine_ok (b:=144) (n:=89) (r:=19)
    (fun j => transfer 19 (p.jump i j) (p.left j) (p.jump j i))
    (fun j => p.M i j * p.L j * p.M j i) (fun j h => (hj ⟨j,h⟩).1)
  apply ht.finish (by decide)
  intro a b
  rw [Matrix.sum_apply]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt
    (sum_le_sum (fun j _ => (hj j).2 a b)) ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

def minus (i : ℕ) (c : Rows) : Entries := fun a b =>
  Int.sub (Int.mul (.ofNat (2^64)) (val 50 (p.right i) a b)) (val 144 c a b)

theorem minus_ok {i : ℕ} {c : Rows} (h : p.agree i) (he : p.collect i = c) :
    showsAt 19 (p.minus i c) (p.D i) := by
  subst c
  intro a b
  rw [D,← p.collect_eq h,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [minus,Int.ofNat_eq_natCast,Nat.cast_pow,Nat.cast_ofNat]
  rfl

end Board

end XY.Square.Weld.Loom
