module

public import XXZ.LoomLane

/-!
# Dyadic scales and signed products between compressed rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

set_option exponentiation.threshold 1024

def packReal (d : ℕ) (X : ZM 19) :=
  ((2:ℝ)^d)⁻¹ • liftInt X

def Packs (a d : ℕ) (x : Rows) (A : RM 19) :=
  x.length = 19 ∧ A = packReal d (block 19 a x)

theorem as_eq (hx : x.length = 19) (a) : asBlock a x = block 19 a x := by
  rw [asBlock,ite_eq_right (show x ≠ [] by intro e; simp [e] at hx)]

theorem packReal_mul (d b : ℕ) (A B : ZM 19) :
    packReal d A * packReal b B = packReal (d+b) (A*B) := by
  simp only [packReal,pow_add,mul_inv,liftInt_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm ((2:ℝ)^b)⁻¹]

theorem packReal_sum {n : ℕ} (d : ℕ) (X : Fin n → ZM 19) :
    (∑ i, packReal d (X i)) = packReal d (∑ i, X i) := by
  simp only [packReal,lift_sum,Finset.smul_sum]

theorem packReal_trace (d : ℕ) (A : ZM 19) :
    trace (packReal d A) = ((2:ℝ)^d)⁻¹ * trace A := by
  rw [packReal,trace_smul,Board.lift_trace,smul_eq_mul]

namespace Board

def both (a : ℕ) (u v : Rows) := v.length == 19 &&
  Test.each 19 fun i => Test.each 19 fun j =>
    val a v i j == sign i * val a u i j * sign j

theorem both_eq {u v : Rows} (hb : both a u v) :
    v.length = 19 ∧ block 19 a v = S * block 19 a u * S := by
  rw [both,Bool.and_eq_true,beq_iff_eq] at hb
  refine ⟨hb.1,?_⟩
  ext i j
  rw [S,mul_diagonal,diagonal_mul]
  exact eq_of_beq (Test.each_iff.mp (Test.each_iff.mp hb.2 i) j)

variable (p : Board) (h : ∀ i : Site, p.Suitable i)

theorem both_packs {u v : Rows} {A : RM 19} (hu : Packs a d u A) (hb : both a u v) :
    Packs a d v (dress (p.bundle h) A) := by
  obtain ⟨hl,he⟩ := both_eq hb
  refine ⟨hl,?_⟩
  rw [he,hu.2,dress]
  simp only [bundle,packReal,liftInt_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem packed_L (i : Site) : Packs 50 51 (p.left i) ((p.bundle h).L i) :=
  ⟨(p.agrees (h i).flip i).1,p.value_L h i⟩

theorem magnify (i j : Site) : (p.bundle h).M i j = packReal 32 (p.M i j) := rfl

end Board

end XY.Square.Weld.Loom
