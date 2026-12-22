module

public import XXZ.Sheet.Gram.FastProof

/-!
# Signed, parallel fixed-point lanes

A row is a single integer. Before a multiplication its common bias is
subtracted once as a geometric series. Intermediate integers may be
negative. Only the final digits require a no-carry bound.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def form (w n : ℕ) (f : ℕ → ℤ) := ∑ j ∈ range n, f j * (2:ℤ)^(w*j)

def scalar (w a x i : ℕ) := (digit w x i : ℤ) - (a : ℤ)

def linear (w n a x : ℕ) : ℤ := (x : ℤ) - (a : ℤ) * (spaced w n : ℤ)

theorem unsigned {w n x : ℕ} (hx : x < 2^(w*n)) :
    ∑ j ∈ range n, digit w x j * (2:ℕ)^(w*j) = x := by
  have h := ordinary_fwd (w := w) (x := x) le_rfl hx (fun _ _ => rfl)
  rw [unpack_forward, ascending, Polynomial.eval_finsetSum] at h
  simpa only [Polynomial.eval_monomial, ← pow_mul] using h

theorem series {w : ℕ} (hw : 0 < w) (n : ℕ) :
    spaced w n = ∑ j ∈ range n, (2:ℕ)^(w*j) := by
  rw [spaced, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  simp_rw [pow_mul]
  have hp : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  have hh (k : ℕ) : (2^w)^k = (∑ x ∈ range k, (2^w)^x) * (2^w-1) + 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, Nat.mul_sub_left_distrib ((2^w)^k), mul_one, pow_succ]
      have hx := Nat.mul_le_mul_left ((2 ^ w) ^ k) hp.le
      rw [mul_one] at hx
      omega
  rw [hh n, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega : 0 < (2:ℕ)^w - 1)]

theorem encode {w n x : ℕ} (hw : 0 < w) (hx : x < 2^(w*n)) (a : ℕ) :
    linear w n a x = form w n (scalar w a x) := by
  have hu : (x:ℤ) = ∑ j ∈ range n, (digit w x j : ℤ) * (2:ℤ)^(w*j) := by
    exact_mod_cast (unsigned hx).symm
  rw [linear, series hw, form, hu]
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum, ← sum_sub_distrib,
    scalar, sub_mul]

theorem form_const {w : ℕ} (hw : 0 < w) (n : ℕ) (c : ℤ) :
    form w n (fun _ => c) = c * (spaced w n : ℤ) := by
  simp only [form, series hw, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]

theorem form_add (w n : ℕ) (f g : ℕ → ℤ) :
    form w n (fun i => f i + g i) = form w n f + form w n g := by
  simp only [form, add_mul, sum_add_distrib]

theorem form_scale (w n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    form w n (fun i => c * f i) = c * form w n f := by
  simp only [form, mul_assoc, Finset.mul_sum]

theorem form_sum (w n : ℕ) {α : Type} (s : Finset α) (f : α → ℕ → ℤ) :
    form w n (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, form w n (f x) := by
  simp only [form, Finset.sum_mul]
  rw [sum_comm]

theorem read {w n : ℕ} {f : ℕ → ℤ}
    (h : ∀ j < n, 0 ≤ f j ∧ f j < (2:ℤ)^w) {i : ℕ} (hi : i < n) :
    (digit w (form w n f).toNat i : ℤ) = f i := by
  let p : Polynomial ℕ := ∑ j ∈ range n, Polynomial.monomial j (f j).toNat
  have hc (d : ℕ) : p.coeff d = if d < n then (f d).toNat else 0 := by
    unfold p
    rw [Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hb (d : ℕ) : p.coeff d < 2^w := by
    rw [hc]
    split
    · have h₁ := h d (by assumption)
      have h₂ := h₁.2
      rw [← Int.toNat_of_nonneg h₁.1] at h₂
      exact_mod_cast h₂
    · positivity
  have hp : form w n f = (↑(p.eval (2^w)) : ℤ) := by
    unfold p
    rw [Polynomial.eval_finsetSum, Nat.cast_sum, form]
    refine sum_congr rfl fun j hj => ?_
    rw [Polynomial.eval_monomial, Nat.cast_mul, Int.toNat_of_nonneg (h _ (mem_range.mp hj)).1,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  rw [hp, Int.toNat_natCast, digit, Nat.shiftRight_eq_div_pow, pow_mul,
    Gram.recover _ (by positivity) p hb, hc, ite_eq_left hi, Int.toNat_of_nonneg (h _ hi).1]

end Strip.Lanes

end SquareBand
