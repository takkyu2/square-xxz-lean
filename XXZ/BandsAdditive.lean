module

public import XXZ.BandsStack

/-!
# Adding tile invoices without rounding any odd-moment coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def value (T : Chart) (d : ℤ) : Bill :=
  fun M r => (oddTerms T M + (d:ℝ)/tableDen*r)/(25*unitPrice)

def combine {α : Type} (s : Finset α) (f : α → Chart) : Chart :=
  fun k i j => ∑ p ∈ s, f p k i j

theorem whole_sum {α : Type} (s : Finset α) (f : α → Chart) (k : ℕ) :
    whole (mirror (combine s f) k) = ∑ p ∈ s, whole (mirror (f p) k) := by
  ext z
  simp only [whole,mirror,combine,Finset.sum_apply,Int.cast_add,Int.cast_sum,add_div,
    sum_div,sum_add_distrib]

theorem value_sum {α : Type} (s : Finset α) (f : α → Chart) (g : α → ℤ)
    (M : Moments) (r : ℝ) :
    value (combine s f) (∑ p ∈ s, g p) M r = ∑ p ∈ s, value (f p) (g p) M r := by
  simp only [value,oddTerms,whole_sum,map_sum,Int.cast_sum,add_div,sum_div,sum_add_distrib,sum_mul]

theorem combine_size {α : Type} (s : Finset α) (f : α → Chart) {c : ℤ}
    (h : ∀ p ∈ s, Size (f p) c) : Size (combine s f) (s.card*c) := by
  intro k hk i hi j hj
  unfold combine
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=s) (fun p hp => h _ hp k hk i hi j hj)

def times (d : ℕ) (f : Chart) : Chart := fun k i j => (d:ℤ)*f k i j

theorem times_size {f : Chart} {c : ℤ} (h : Size f c) (d : ℕ) : Size (times d f) (d*c) := by
  intro k hk i hi j hj
  rw [times,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h k hk i hi j hj) (by positivity)

theorem plus_size {f g : Chart} {c d : ℤ} (h : Size f c) (j : Size g d) :
    Size (f+g) (c+d) :=
  fun _ hk _ hi _ hj => (abs_add_le _ _).trans (add_le_add (h _ hk _ hi _ hj) (j _ hk _ hi _ hj))

theorem whole_mix (f g : Chart) (d k : ℕ) :
    whole (mirror (f + times d g) k) =
      whole (mirror f k) + (d:ℝ) • whole (mirror g k) := by
  ext z
  simp only [whole,mirror,times,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,
    Int.cast_natCast]
  ring

theorem value_mix (f g : Chart) (x y : ℤ) (d : ℕ) (M : Moments) (r : ℝ) :
    value (f + times d g) (x+d*y) M r =
      value f x M r + d*value g y M r := by
  simp only [value,oddTerms,whole_mix,map_add,map_smul,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    smul_eq_mul]
  ring

theorem fold_mix (f g : Chart) (d : ℕ) :
    foldPrice (f + times d g) = foldPrice f + d*foldPrice g := by
  change Strip.Lanes.form 480 144 (fun i => lanes f i + (d:ℤ)*lanes g i) = _
  rw [form_add,form_scale]
  rfl

end XY.Square.Bands.Ledger
