module

public import XXZ.Sheet.Strip.Bundle

/-!
# Executable row tests

The divisions in the transported-density test are rounded upward by
adding one after Euclidean division. All scales and root enclosures are
checked as integers. Only finite sums enter the tests.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Test

open Finset Matrix Lanes

def each (r : ℕ) (f : ℕ → Bool) := (List.range r).all f

def count (r : ℕ) (f : ℕ → ℕ) := ((List.range r).map f).sum

def coord (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0

def level (r D : ℕ) (p : List ℕ) : Bool :=
  p.length == r && count r (coord p) == D

def roots (r : ℕ) (q u : List ℕ) : Bool :=
  each r fun i => 0 < coord u i && (coord u i)^2 ≤ coord q i

def residual (b S : ℕ) (gs : List (List ℕ)) (t : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (total b gs i j - if i = j then ((S^2 * t i : ℕ) : ℤ) else 0).natAbs

def defect (r b S E : ℕ) (gs : List (List ℕ)) : Bool :=
  each r fun i => count r (residual b S gs (fun _ => 1) i) * E ≤ S^2

def up (x y : ℕ) := x / y + 1

def drift (r b S H : ℕ) (fs : List (List ℕ)) (q u : List ℕ) : Bool :=
  each r fun i => count r (fun j =>
    up (residual b S fs (coord q) i j) (coord u j)) * H ≤ coord u i * S^2

variable {r b w S D E H : ℕ} {p q u : List ℕ} {t : Bundle}

theorem each_iff {f : ℕ → Bool} : each r f = true ↔ ∀ i : Fin r, f i = true := by
  simp [each, Fin.forall_iff]

theorem count_eq (r : ℕ) (f : ℕ → ℕ) :
    count r f = ∑ i : Fin r, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold count
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem cast_count (r : ℕ) (f : ℕ → ℕ) :
    (count r f : ℝ) = ∑ i : Fin r, (f i : ℝ) := by
  rw [count_eq, Nat.cast_sum]

theorem level_eq (h : level r D p = true) :
    p.length = r ∧ ∑ i : Fin r, coord p i = D := by
  simpa only [level,Bool.and_eq_true,beq_iff_eq,count_eq] using h

theorem level_bound (h : level r D p = true) (i : Fin r) :
    |(p[i.val]?.getD 0 : ℤ)| ≤ (D:ℤ) := by
  have hh : coord p i ≤ D := by
    rw [← (level_eq h).2]
    exact single_le_sum (f := fun i : Fin r => coord p i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hh

theorem level_unit (hd : 0 < D) (h : level r D p = true) :
    ∑ i, prob r D p i = 1 := by
  simp only [prob, ← sum_div]
  change (∑ i : Fin r, (coord p i:ℝ)) / (D:ℝ) = _
  rw [← Nat.cast_sum, (level_eq h).2, div_self (by positivity)]

theorem level_pos (D r : ℕ) (p : List ℕ) : (diagonal (prob r D p)).PosSemidef :=
  PosSemidef.diagonal fun i => by unfold prob; positivity

theorem roots_eq (h : roots r q u = true) (i : Fin r) :
    0 < coord u i ∧ coord u i ^ 2 ≤ coord q i := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using each_iff.mp h i

theorem residual_eq {x : List (List ℕ)} {A : Rect r r} (f : ℕ → ℕ)
    (h : ∀ i j : Fin r, total b x i j = A i j) (i j : Fin r) :
    (residual b S x f i j : ℝ) = |(diagError A (S^2) (fun a => f a.val) i j : ℝ)| := by
  rw [residual, h i j]
  by_cases he : i = j
  · subst j
    simp [diagError]
  · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp [diagError,he,hn]

theorem up_le {y : ℕ} (hy : 0 < y) (x : ℕ) :
    (x:ℝ) / y ≤ (up x y:ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h : x < up x y * y := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

end Strip.Test

end SquareBand
