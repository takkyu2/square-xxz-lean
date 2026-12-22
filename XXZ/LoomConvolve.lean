module

public import XXZ.LoomFidelity

/-!
# A signed scalar product from a single multiplication with a final bias
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {n w : ℕ}

open SquareBand.Gram

namespace Contraction
variable {I : Type} [Fintype I]

def coeff (e : I → ℕ) (n : ℕ) (x y : I → ℤ) (k : ℕ) :=
  ∑ i, ∑ j, if e i + (n - 1 - e j) = k then x i * y j else 0

def forward (w : ℕ) (e : I → ℕ) (x : I → ℤ) :=
  ∑ i, x i * (2:ℤ)^(w * e i)

def backward (w n : ℕ) (e : I → ℕ) (x : I → ℤ) :=
  ∑ i, x i * (2:ℤ)^(w * (n-1-e i))

theorem distributed {e : I → ℕ} (he : ∀ i, e i < n) (w : ℕ) (x y : I → ℤ) :
    form w (2*n) (coeff e n x y) = forward w e x * backward w n e y := by
  unfold forward backward coeff
  rw [form_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [form_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hi := he i
  have ht : e i + (n-1-e j) ∈ range (2*n) := mem_range.mpr (by omega)
  simp only [form,ite_mul,zero_mul,sum_ite_eq,ite_eq_left ht,Nat.mul_add,pow_add]
  ring

theorem center {e : I → ℕ} (he : ∀ i, e i < n) (hi : Function.Injective e) (x y : I → ℤ) :
    coeff e n x y (n-1) = ∑ i, x i * y i := by
  unfold coeff
  refine sum_congr rfl fun i _ => ?_
  have eq (j : I) : e i + (n-1-e j) = n-1 ↔ i = j := by
    rw [← hi.eq_iff]
    have := he j
    omega
  simp only [eq,sum_ite_eq,mem_univ,↓reduceIte]

theorem coeff_bound (e : I → ℕ) (n : ℕ) {x y : I → ℤ} {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) (k : ℕ) :
    |coeff e n x y k| ≤ Fintype.card I * (Fintype.card I * (a*b)) := by
  have he (i j : I) :
      |if e i + (n-1-e j) = k then x i * y j else 0| ≤ a*b := by
    split
    · rw [abs_mul]; exact mul_le_mul (hx i) (hy j) (abs_nonneg _) ha
    rw [abs_zero]; exact mul_nonneg ha hb
  unfold coeff
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => he i j)))) ?_)
  simp [sum_const,card_univ]


def middleLane (w n : ℕ) (X Y : ℤ) :=
  scalar w (offset w) ((offset w:ℤ) * spaced w (2*n) + X*Y).toNat (n-1)

theorem dot_result {e : I → ℕ}
    (he : ∀ i, e i < n) (hi : Function.Injective e) (hn : 0 < n) (hw : 0 < w)
    {x y : I → ℤ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (Fintype.card I:ℤ) * (Fintype.card I * (a*b)) < offset w)
    (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) :
    middleLane w n (forward w e x) (backward w n e y) = ∑ i, x i * y i := by
  have hh : (2:ℤ)^w = 2*(offset w : ℤ) := by
    simp only [offset,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',Nat.sub_add_cancel hw]
  have ht (k) (_ : k < 2*n) :
      0 ≤ (offset w:ℤ) + coeff e n x y k ∧ (offset w:ℤ) + coeff e n x y k < 2^w := by
    have hz := abs_lt.mp ((coeff_bound e n ha hb hx hy k).trans_lt hc)
    omega
  have hr := Lanes.read ht (show n-1 < 2*n by omega)
  rw [form_add,form_const hw,distributed he,center he hi] at hr
  rw [middleLane,Lanes.scalar,hr]; ring

end Contraction

end XY.Square.Weld.Loom
