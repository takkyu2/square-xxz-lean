module

public import XXZ.LoomSum

/-!
# The reversal signs and the two matrix inequalities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

def sign (i : ℕ) : ℤ := if i < 9 then 1 else -1

def S : ZM 19 := diagonal (fun i => sign i)

theorem S_symm : Sᵀ = S := diagonal_transpose _

def reversed (i : ℕ) := Test.each 19 fun a => Test.each 19 fun b =>
  val 50 (p.left i) a b == sign a * val 50 (p.right i) a b * sign b

theorem reversed_ok {i : ℕ} (h : p.reversed i) :
    p.L i = S * p.R i * S := by
  ext a b
  rw [S,mul_diagonal,diagonal_mul]
  exact eq_of_beq (Test.each_iff.mp (Test.each_iff.mp h a) b)

structure Suitable (i : ℕ) : Prop where
  flip : p.agree i
  rev : p.reversed i
  sym : (p.R i)ᵀ = p.R i
  nonneg : (liftInt (p.R i)).PosSemidef

theorem suitable_ok (i : ℕ) (g : Rows) (ha : p.agree i)
    (hl : p.reversed i) (hr : symmetric 19 50 (p.right i))
    (hg : positive 19 (2^56) (first 50 (p.right i)) g) : p.Suitable i := by
  have h := (symmetric_ok (by decide : 19 ≤ 32) (by decide : 0 < 50) hr).2
  exact ⟨ha,hl,h,positive_ok (by decide) (first_ok 19 50 (p.right i)) h hg⟩

theorem swap_ok {i : ℕ} (h : p.Suitable i) (j : Site) : (p.M i j)ᵀ = p.M j i :=
  matching_ok (by decide : 0 < 19) (by decide) (p.agrees h.flip j).2

theorem left_symm {i : ℕ} (h : p.Suitable i) : (p.L i)ᵀ = p.L i := by
  rw [p.reversed_ok h.rev,transpose_mul,transpose_mul,h.sym,S_symm,Matrix.mul_assoc]

theorem D_symm (h : ∀ i : Site, p.Suitable i) (i : Site) : (p.D i)ᵀ = p.D i := by
  simp only [D,total,transpose_sub,transpose_smul,(h i).sym,transpose_sum,transpose_mul,
    p.swap_ok (h _),p.left_symm (h _),Matrix.mul_assoc]

theorem D_pos (h : ∀ i : Site, p.Suitable i) (i : Site) (c z : Rows)
    (hc : p.collect i = c)
    (hz : positive 19 (2^88) (p.minus i c) z) :
    (liftInt (p.D i)).PosSemidef :=
  positive_ok (by decide) (p.minus_ok (h i).flip hc) (p.D_symm h i) hz

end Board

end XY.Square.Weld.Loom
