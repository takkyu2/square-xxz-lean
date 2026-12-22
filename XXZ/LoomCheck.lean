module

public import XXZ.LoomClose

/-!
# Integer positivity tests for the right boundary and the defect
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

def gram (r : ℕ) (g : Rows) := mult r 64 64 136 g (trans r 64 g)

def positive (r e : ℕ) (f : Entries) (g : Rows) :=
  g.length == r && close r (2^32) e f (val 136 (gram r g))

theorem positive_ok {f : Entries} {A : ZM r} {e : ℕ} {g : Rows}
    (hr : r ≤ 32) (hf : showsAt r f A) (hs : Aᵀ = A)
    (h : positive r e f g) : (liftInt A).PosSemidef := by
  rw [positive,Bool.and_eq_true,beq_iff_eq] at h
  apply psd (by decide : 0 < (2:ℕ)^32) hf (B:=block r 136 (gram r g))
    (fun _ _ => rfl) h.2 hs
  rw [gram,(mult_ok (by decide : space 64 64 136) hr h.1 (trans_size ..)).2,
    trans_value (by decide) hr h.1,liftInt_mul,liftInt_transpose]
  exact posSemidef_self_mul_conjTranspose _

def first (a : ℕ) (x : Rows) : Entries := val a x

theorem first_ok (r a : ℕ) (x : Rows) : showsAt r (first a x) (block r a x) :=
  fun _ _ => rfl

def symmetric (r a : ℕ) (x : Rows) :=
  x.length == r && trans r a x == x

theorem symmetric_ok (hr : r ≤ 32) (ha : 0 < a) (h : symmetric r a x) :
    x.length = r ∧ (block r a x)ᵀ = block r a x := by
  rw [symmetric,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  exact ⟨h.1, by rw [← trans_value ha hr h.1,h.2]⟩

end XY.Square.Weld.Loom
