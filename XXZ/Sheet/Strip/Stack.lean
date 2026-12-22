module

public import XXZ.Sheet.Strip.Split

/-!
# Horizontal and vertical block multiplication

The two matrix lists have a common order for the contracted physical
symbols. The fused computation is one ordinary rectangular product.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Gram

def stick (a k : ℕ) (u v : ℕ) :=
  normal a k u + (v <<< (k*a))

def columns (a k m : ℕ) : Slices → Rows
  | [] => List.replicate m 0
  | x::xs => List.zipWith (stick a k) x (columns a k m xs)

variable {a k m n t i j b : ℕ} {xs ys : Slices}

theorem stick_lo (hj : j < k) (a u v : ℕ) :
    digit a (stick a k u v) j = digit a u j := by
  rw [stick,Nat.shiftLeft_eq,mul_comm v,low_digit hj, normal_digit hj]

theorem stick_hi (a k u v j : ℕ) :
    digit a (stick a k u v) (k+j) = digit a v j := by
  rw [stick,Nat.shiftLeft_eq,mul_comm v,high_digit]
  rw [normal,Nat.shiftLeft_eq,one_mul,mul_comm a]
  exact Nat.mod_lt _ (by positivity)

theorem columns_length (h : ∀ x ∈ xs, x.length = m) (a k : ℕ) :
    (columns a k m xs).length = m := by
  induction xs with
  | nil => simp [columns]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [columns,List.length_zipWith,h.1,ih h.2,min_self]

theorem columns_entry (h : ∀ x ∈ xs, x.length = m)
    (ht : t < xs.length) (hi : i < m) (hj : j < k) (a : ℕ) :
    val a (columns a k m xs) i (t*k+j) = val a (xs[t]?.getD []) i j := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    have hc : i < (columns a k m (x::xs)).length := by rwa [columns_length h]
    simp only [List.forall_mem_cons] at h
    rw [val,List.getElem?_eq_getElem hc,Option.getD_some,scalar]
    unfold columns at hc ⊢
    rw [List.getElem_zipWith]
    cases t with
    | zero =>
      rw [zero_mul,zero_add,stick_lo hj,List.getElem?_cons_zero,Option.getD_some,
        val,List.getElem?_eq_getElem (by omega : i < x.length), Option.getD_some]
      rfl
    | succ t =>
      rw [Nat.succ_mul,add_comm (t*k),add_assoc,stick_hi,List.getElem?_cons_succ,
        ← ih h.2 (Nat.lt_of_succ_lt_succ ht)]
      rw [val,List.getElem?_eq_getElem (by rwa [columns_length h.2]), Option.getD_some]
      rfl

theorem stack_length (h : ∀ y ∈ ys, y.length = k) :
    ys.flatten.length = ys.length * k := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.flatten_cons,List.length_append,h.1,ih h.2,List.length_cons,Nat.succ_mul,add_comm]

theorem stack_entry (h : ∀ y ∈ ys, y.length = k) (ht : t < ys.length)
    (hi : i < k) (b j : ℕ) :
    val b ys.flatten (t*k+i) j = val b (ys[t]?.getD []) i j := by
  induction ys generalizing t with
  | nil => simp at ht
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    cases t with
    | zero => simp [val,List.getElem?_append_left (show i < y.length by omega)]
    | succ t =>
      rw [List.flatten_cons,val,Nat.succ_mul,add_comm (t*k),add_assoc,
        List.getElem?_append_right (by omega : y.length ≤ k+(t*k+i)),h.1,
        Nat.add_sub_cancel_left,List.getElem?_cons_succ]
      exact ih h.2 (Nat.lt_of_succ_lt_succ ht)

theorem block_product (hx : ∀ x ∈ xs, x.length = m) (hy : ∀ y ∈ ys, y.length = k)
    (hl : xs.length = t) (hr : ys.length = t) (a b n : ℕ) :
    matrix m (t*k) a (columns a k m xs) * matrix (t*k) n b ys.flatten =
      ∑ s : Fin t, matrix m k a (xs[s.val]?.getD []) * matrix k n b (ys[s.val]?.getD []) := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv (m:=t) (n:=k)), Fintype.sum_prod_type,
    Matrix.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun r _ => ?_
  have he : (finProdFinEquiv (s,r)).val = s.val*k + r.val := by
    change r.val + k*s.val = _
    ring
  simp only [matrix,Matrix.of_apply,he]
  rw [columns_entry hx (show s.val < xs.length by rw [hl];exact s.isLt) i.isLt r.isLt,
    stack_entry hy (show s.val < ys.length by rw [hr];exact s.isLt) r.isLt]

theorem wide_flatten (b a n d : ℕ) (ys : Slices) :
    wide a b n d ys.flatten = (ys.map (wide a b n d)).flatten := by
  unfold wide
  rw [List.map_flatten]

end Strip.Lanes

end SquareBand
