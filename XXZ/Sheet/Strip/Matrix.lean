module

public import XXZ.Sheet.Strip.Accumulate

/-!
# Rectangular integer matrices and checked words

The relation between a list of row polynomials and a matrix is additive
before rounding. The same argument handles a weighted virtual trace.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

variable {m n k b w d : ℕ}

def matrix (m n w : ℕ) (xs : List ℕ) : Rect m n := Matrix.of fun i j => val w xs i j

def weights (k : ℕ) (p : List ℕ) : Rect k k :=
  diagonal fun i => (p[i.val]?.getD 0 : ℤ)

def Encodes (b : ℕ) (xs : List ℤ) (A : Rect m n) : Prop :=
  ∃ f : ℕ → ℕ → ℤ, Represents b n m xs f ∧ ∀ (i : Fin m) (j : Fin n), f i.val j.val = A i j

theorem swap_matrix {t : ℕ} {xs : List ℕ} (hw : 0 < w) (hd : n ≤ 2^d)
    (hk : m ≤ 2^t) (hl : xs.length = m) :
    matrix n m w (swap w n d t xs) = (matrix m n w xs)ᵀ := by
  ext i j
  exact swap_at hw hd (hl ▸ hk) (hl ▸ j.isLt) i.isLt

theorem matrix_bound (hw : 0 < w) (xs : List ℕ) (i : Fin m) (j : Fin n) :
    |matrix m n w xs i j| ≤ (offset w:ℤ) := val_bound hw _ i j

namespace Encodes
variable {A B : Rect m n} {xs ys : List ℤ}

theorem extend {x : List ℕ} (hw : 0 < w) (hb : w ≤ b) (hd : n ≤ 2^d) (hx : x.length = m) :
    Encodes b (Lanes.extend w b n d x) (matrix m n w x) := by
  subst m
  exact ⟨_,Represents.extend hw hb hd x,fun _ _ => rfl⟩

theorem scaled {p : List ℕ} (hx : Encodes b xs A) (hp : p.length = m) :
    Encodes b (Lanes.scaled p xs) (weights m p * A) := by
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨_,hf.scaled hp,fun i j => ?_⟩
  simp only [weights, diagonal_mul, he i j]

theorem times (hx : Encodes b xs A) {u : List ℕ} (hu : u.length = k) (w : ℕ) :
    Encodes b (Lanes.times w u xs) (matrix k m w u * A) := by
  obtain ⟨f,hf,he⟩ := hx
  subst k
  refine ⟨_, hf.times w u, fun i j => ?_⟩
  rw [Matrix.mul_apply, timesEntry, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun r _ => congrArg (val w u i r * ·) (he r j)

theorem add (hx : Encodes b xs A) (hy : Encodes b ys B) :
    Encodes b (List.zipWith (·+·) xs ys) (A+B) := by
  obtain ⟨f,hf,he⟩ := hx
  obtain ⟨g,hg,hh⟩ := hy
  exact ⟨_,hf.add hg,fun i j => congrArg₂ (·+·) (he i j) (hh i j)⟩

theorem zero (b m n : ℕ) : Encodes b (List.replicate m 0) (0 : Rect m n) :=
  ⟨_,Represents.zero _ _ _,fun _ _ => rfl⟩

theorem finish (hx : Encodes b xs A) (hb : 0 < b)
    (h : ∀ i j, |A i j| < (offset b:ℤ)) :
    matrix m n b (Lanes.finish b n xs) = A := by
  obtain ⟨f,hf,he⟩ := hx
  have hh (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) : |f i j| < (offset b:ℤ) := by
    rw [he ⟨i,hi⟩ ⟨j,hj⟩]
    apply h
  ext i j
  exact (hf.finish hb hh i.isLt j.isLt).trans (he i j)

end Encodes

theorem cap_product {A : Rect m k} {B : Rect k n} {a c : ℤ}
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ c) (i : Fin m) (j : Fin n) :
    |(A*B) i j| ≤ k * (a*c) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (r : Fin k) (_ : r ∈ univ) : |A i r * B r j| ≤ a * c := by
    rw [abs_mul]
    exact mul_le_mul (ha i r) (hb r j) (abs_nonneg _) ((abs_nonneg _).trans (ha i r))
  simpa using sum_le_sum h

end Strip.Lanes

end SquareBand
