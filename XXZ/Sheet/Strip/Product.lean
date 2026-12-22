module

public import XXZ.Sheet.Strip.Lanes

/-!
# Row times rectangular matrix in a single integer

The first input is a packed row. Each entry of the second list is an
entire signed row polynomial. No lookup occurs inside a scalar multiply.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def accum (u a x : ℕ) : List ℤ → ℤ
  | [] => 0
  | y::ys => scalar u a x 0 * y + accum u a (x >>> u) ys

def row (u w n a b c x : ℕ) (ys : List ℕ) : ℕ :=
  ((c:ℤ) * (spaced w n : ℤ) + accum u a x (ys.map (linear w n b))).toNat

def inner (u w a b x : ℕ) (ys : List ℕ) (j : ℕ) : ℤ :=
  ∑ i ∈ range ys.length, scalar u a x i * scalar w b (ys[i]?.getD 0) j

theorem scalar_step (u a x i : ℕ) :
    scalar u a (x >>> u) i = scalar u a x (i+1) := by
  rw [scalar, scalar, digit, digit, ← Nat.shiftRight_add, Nat.mul_succ, add_comm u]

theorem accum_sum (u a x : ℕ) (ys : List ℤ) :
    accum u a x ys = ∑ i ∈ range ys.length, scalar u a x i * (ys[i]?.getD 0) := by
  induction ys generalizing x with
  | nil => simp [accum]
  | cons y ys ih =>
    rw [accum, ih, List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
      scalar_step, add_comm]

theorem accum_form {w n : ℕ} (hw : 0 < w) {ys : List ℕ}
    (hl : ∀ y ∈ ys, y < 2^(w*n)) (u a b x : ℕ) :
    accum u a x (ys.map (linear w n b)) = form w n (inner u w a b x ys) := by
  rw [accum_sum, List.length_map]
  unfold inner
  rw [form_sum w n _ (fun i j => scalar u a x i * scalar w b (ys[i]?.getD 0) j)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rw [form_scale w n (scalar u a x i) (scalar w b ys[i]), encode hw (hl _ (List.getElem_mem _))]

theorem correctness {u w n a b c x : ℕ} {ys : List ℕ} (hw : 0 < w)
    (hl : ∀ y ∈ ys, y < 2^(w*n))
    (hm : ∀ j < n, 0 ≤ (c:ℤ) + inner u w a b x ys j ∧
      (c:ℤ) + inner u w a b x ys j < 2^w) {j : ℕ} (hj : j < n) :
    scalar w c (row u w n a b c x ys) j = inner u w a b x ys j := by
  have hr := read (f := fun j => (c:ℤ) + inner u w a b x ys j) hm hj
  rw [form_add, form_const hw, ← accum_form hw hl] at hr
  rw [scalar, row, hr]
  ring

theorem cap {u w n a b x : ℕ} {ys : List ℕ} {A B : ℤ}
    (hx : ∀ i < ys.length, |scalar u a x i| ≤ A)
    (hy : ∀ y ∈ ys, ∀ j < n, |scalar w b y j| ≤ B) {j : ℕ} (hj : j < n) :
    |inner u w a b x ys j| ≤ ys.length * (A * B) := by
  rw [inner]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) (hi : i ∈ range ys.length) :
      |scalar u a x i * scalar w b (ys[i]?.getD 0) j| ≤ A * B := by
    have hi' := mem_range.mp hi
    rw [abs_mul, List.getElem?_eq_getElem hi', Option.getD_some]
    exact mul_le_mul (hx i hi') (hy _ (List.getElem_mem _) _ hj)
      (abs_nonneg _) ((abs_nonneg _).trans (hx i hi'))
  simpa using (sum_le_sum h)

theorem row_correct {u w n a b c x : ℕ} {ys : List ℕ} {A B : ℤ}
    (hw : 0 < w) (hl : ∀ y ∈ ys, y < 2^(w*n))
    (hx : ∀ i < ys.length, |scalar u a x i| ≤ A)
    (hy : ∀ y ∈ ys, ∀ j < n, |scalar w b y j| ≤ B)
    (h₁ : (ys.length:ℤ) * (A * B) ≤ c)
    (h₂ : (c:ℤ) + ys.length * (A * B) < 2^w) {j : ℕ} (hj : j < n) :
    scalar w c (row u w n a b c x ys) j = inner u w a b x ys j := by
  refine correctness hw hl (fun i hi => ?_) hj
  have h := abs_le.mp (cap hx hy hi)
  omega

end Strip.Lanes

end SquareBand
