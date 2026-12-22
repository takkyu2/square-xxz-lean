module

public import XXZ.BandsGuarded

/-!
# Signed column packing for all harmonics in a chart
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

abbrev Rows := ℕ → ℕ

def source (A : Rows) (k i j : ℕ) := (raw 88 (A i) (26*k+j):ℤ)-2^87

def entryAt (A : Rows) (k i j : ℕ) := (raw 352 (clip 88 352 182 (A i)) (26*k+j):ℤ)-2^87

def Paired (C : Chart) (A : Rows) :=
  ∀ k < 7, ∀ i < 26, ∀ j < 26, entryAt A k i j = C k i j + C k j i

def pairTest (C : Chart) (A : Rows) :=
  (List.range 7).all fun k => (List.range 26).all fun i => (List.range 26).all fun j =>
    entryAt A k i j == C k i j + C k j i

theorem paired_of_test {C : Chart} {A : Rows} (h : pairTest C A) : Paired C A := by
  simpa only [pairTest,List.all_eq_true,List.mem_range,beq_iff_eq,Paired] using h

theorem Paired.limited {C : Chart} {A : Rows} (hp : Paired C A) : Limited C := by
  intro k hk i hi j hj
  rw [← hp _ hk _ hi _ hj,entryAt,raw_eq,abs_le]
  have hh : digit 352 (clip 88 352 182 (A i)) (26*k+j) < 2^88 :=
    fwd_bound (by decide) (by omega : 26*k+j < 182) 0 (A i)
  omega

def wideColumn (A : Rows) (i : ℕ) :=
  linear 352 182 (2^87) (clip 88 352 182 (A i))

set_option exponentiation.threshold 65536 in
theorem wide_column {C : Chart} {A : Rows} (hp : Paired C A) (hi : i < 26) :
    wideColumn A i = Strip.Lanes.form 352 182
      (fun j => C (j/26) i (j%26) + C (j/26) (j%26) i) := by
  unfold wideColumn
  have hc : clip 88 352 182 (A i) < 2^(352*182) := by
    simp only [clip,packedLanes,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [encode (by decide) hc]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  dsimp only
  rw [← hp (j/26) (by omega) _ hi (j%26) (by omega),entryAt,raw_eq,
    show 26*(j/26)+j%26=j by omega,scalar,
    Nat.cast_pow,Nat.cast_ofNat]

def isum (n : ℕ) (f : Data) := ((List.range n).map f).sum
theorem isum_eq (n : ℕ) (f : Data) : isum n f = ∑ j ∈ range n, f j := by
  unfold isum
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

def west (A : Rows) (X : Data) := isum 26 fun i => X i * wideColumn A i

def east (Y : Data) := isum 26 fun j => Y j * 2^(352*(25-j))

theorem west_eq {C : Chart} {A : Rows} (hp : Paired C A) (X : Data) :
    west A X = Strip.Lanes.form 352 182 (interleave C X) := by
  rw [west,isum_eq]
  unfold interleave columnVal
  rw [form_sum 352 182 (range 26)
    (fun i j => (C (j/26) i (j%26)+C (j/26) (j%26) i)*X i)]
  refine sum_congr rfl fun i hi => ?_
  rw [wide_column hp (mem_range.mp hi),← form_scale]
  simp only [mul_comm (X i)]

theorem east_eq (Y : Data) : east Y = reverseWord Y := isum_eq ..

end XY.Square.Bands.Ledger
