module

public import XXZ.WeldPad
public import XXZ.Sheet.Strip.Batch
public import XXZ.Sheet.Strip.TestSound
public import XXZ.Sheet.Strip.Contraction

/-!
# Signed square products on the virtual space of a band
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

abbrev ZM (r : ℕ) := Rect r r
abbrev RM (r : ℕ) := Mat (Fin r)

def block (r w : ℕ) (x : Rows) : ZM r := matrix r r w x

def trans (r w : ℕ) (x : Rows) := swap w r 5 5 x

theorem trans_value (ha : 0 < a) (hr : r ≤ 32) (hx : x.length = r) :
    block r a (trans r a x) = (block r a x)ᵀ :=
  swap_matrix ha hr hr hx

theorem trans_size (r w : ℕ) (x : Rows) : (trans r w x).length = r := swap_length ..

def mult (r a c b : ℕ) (x y : Rows) := Lanes.product a c b r 5 x y

def space (a c b : ℕ) :=
  decide (0 < a ∧ 0 < c ∧ c ≤ b ∧ 32 * 2^a < 2^b ∧
    32 * ((offset a:ℤ) * offset c) < offset b)

theorem mult_ok (h : space a c b) (hr : r ≤ 32)
    (hx : x.length = r) (hy : y.length = r) :
    (mult r a c b x y).length = r ∧
    block r b (mult r a c b x y) = block r a x * block r c y := by
  obtain ⟨ha,hc,hb,hu,hv⟩ := of_decide_eq_true h
  refine fast_matrix ha hc hb (d:=5) hr hx hy ?_ ?_ rfl rfl
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) hu
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (r:ℤ) ≤ 32 by exact_mod_cast hr)
    (by positivity)) hv

theorem lift_scale (u : ℤ) (A : ZM r) :
    liftInt (u • A) = (u:ℝ) • liftInt A := by
  ext i j
  simp [liftInt]

theorem lift_sub (A B : ZM r) : liftInt (A-B) = liftInt A - liftInt B := by
  ext i j
  simp [liftInt]

theorem lift_add (A B : ZM r) : liftInt (A+B) = liftInt A + liftInt B := by
  ext i j
  simp [liftInt]

theorem lift_sum {ι : Type} (s : Finset ι) (A : ι → ZM r) :
    liftInt (∑ i ∈ s, A i) = ∑ i ∈ s, liftInt (A i) := by
  ext i j
  simp [liftInt,Matrix.sum_apply]

theorem lift_symm {A : ZM r} (h : Aᵀ = A) : (liftInt A).IsHermitian := by
  rw [IsHermitian,← liftInt_transpose,h]

theorem lift_t (A : ZM r) : liftInt Aᵀ = (liftInt A)ᵀ := by
  rw [liftInt_transpose,conjTranspose_eq_transpose_of_trivial]

end XY.Square.Weld.Loom
