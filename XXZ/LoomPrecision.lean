module

public import XXZ.LoomLeaves

/-!
# Account for both truncations in each signed product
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

def fraction (x : ℤ) : ℝ := x / 2^69

theorem fraction_cap (X : Rows) (i j) : |fraction (val 64 X i j)| ≤ 1/64 := by
  have ht : |(val 64 X i j : ℝ)| ≤ (offset 64 : ℝ) := by
    exact_mod_cast val_bound (by decide : 0 < 64) X i j
  rw [fraction,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^69)]
  norm_num [offset] at ht ⊢
  linarith

theorem product_cap {a b x y : ℝ} (ha : |a| ≤ 1/64) (hb : |b| ≤ 1/64)
    (hx : |x-a| ≤ 1/2^69) (hy : |y-b| ≤ 1/2^69) :
    |x*y-a*b| ≤ 6/10^23 := by
  have hl : |x| ≤ 1/64 + 1/2^69 :=
    by
      have ho := abs_sub_le x a 0
      simp only [sub_zero] at ho
      rw [add_comm]; exact ho.trans (add_le_add hx ha)
  calc
    _ = |x*(y-b) + (x-a)*b| := by ring_nf
    _ ≤ |x*(y-b)| + |(x-a)*b| := abs_add_le ..
    _ ≤ (1/64+1/2^69) * (1/2^69) + (1/2^69) * (1/64) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hl hy (abs_nonneg _) (by positivity))
        (mul_le_mul hx hb (abs_nonneg _) (by positivity))
    _ ≤ _ := by norm_num

variable (h : ∀ i : Site, p.Suitable i)

theorem dressed (A : RM 19) (i j : V) :
    dress (p.bundle h) A i j = (sign i : ℝ) * A i j * sign j := by
  have eq : (p.bundle h).S = diagonal (fun i : V => (sign i : ℝ)) := by
    ext x y
    by_cases he : x = y <;> simp [bundle,S,liftInt,he]
  rw [dress,eq,mul_diagonal,diagonal_mul]

def measure (X Y : Rows) (i j : V) :=
  sign i * val 64 X i j * val 64 Y i j * sign j

theorem sample_error {X Y : Rows} {A B : RM 19} (hx : Approx X A) (hy : Approx Y B)
    (i j : V) :
    |A i j * dress (p.bundle h) B i j - (measure X Y i j : ℝ) / 2^138| ≤ 6/10^23 := by
  have hd := product_cap (fraction_cap X i j) (fraction_cap Y i j) (hx.2 i j) (hy.2 i j)
  have hs (x : ℕ) : |(sign x : ℝ)| = 1 := by rw [sign]; split <;> norm_num
  rw [p.dressed h,show A i j * ((sign i : ℝ) * B i j * sign j) - (measure X Y i j : ℝ) / 2^138 =
    (sign i : ℝ) * (A i j * B i j - fraction (val 64 X i j) * fraction (val 64 Y i j)) * sign j by
      simp only [measure,fraction,Int.cast_mul]; ring]
  rwa [abs_mul,abs_mul,hs,hs,one_mul,mul_one]

end Board

end XY.Square.Weld.Loom
