module

public import XXZ.LoomSpins

/-!
# Checking two unnormalised traces at each column
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

def addUp (n : ℕ) (f : ℕ → ℤ) := ((List.range n).map f).sum

theorem addUp_eq (n : ℕ) (f : ℕ → ℤ) : addUp n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold addUp
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

def dot (n : ℕ) (u v : Entries) := addUp n fun i =>
  addUp n fun j => Int.mul (u i j) (v j i)

theorem dot_ok {u v : Entries} {A B : ZM r} (ha : showsAt r u A) (hb : showsAt r v B) :
    dot r u v = trace (A*B) := by
  rw [dot,addUp_eq,trace]
  simp only [addUp_eq,diag_apply,Matrix.mul_apply,ha _ _,hb _ _]
  rfl

namespace Board
variable (p : Board)

structure Read (i : ℕ) (a d : ℤ) : Prop where
  right : p.Suitable i
  legal : p.allowed i
  node : trace (p.L i * p.R i) = a
  loss : trace (p.L i * p.D i) = d
  defect : (∀ j : Site, p.Suitable j) → i < 89 → (liftInt (p.D i)).PosSemidef

theorem read (i : ℕ) (g z c : Rows) (a d : ℤ)
    (ha : p.agree i) (hl : p.reversed i) (hr : symmetric 19 50 (p.right i))
    (hg : positive 19 (2^56) (first 50 (p.right i)) g)
    (hc : p.collect i = c)
    (hz : positive 19 (2^88) (p.minus i c) z)
    (hu : p.allowed i)
    (ha' : dot 19 (first 50 (p.left i)) (first 50 (p.right i)) = a)
    (hd' : dot 19 (first 50 (p.left i)) (p.minus i c) = d) :
    p.Read i a d :=
  ⟨p.suitable_ok i g ha hl hr hg,hu,
    (dot_ok (first_ok 19 50 (p.left i)) (first_ok 19 50 (p.right i))).symm.trans ha',
    (dot_ok (first_ok 19 50 (p.left i)) (p.minus_ok ha hc)).symm.trans hd',
    fun h hi => p.D_pos h ⟨i,hi⟩ c z hc hz⟩

end Board

end XY.Square.Weld.Loom
