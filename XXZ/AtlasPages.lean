module

public import XXZ.AtlasArea

/-!
# Independent pages for wide moment vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}
  {F : Family} {p q : Region} {x y : World → ℝ}

abbrev Pages := ℕ → Report

def page (D : Index) (k : ℕ) : Index := fun j => D (512*k+j)

def Amount (D : Index) (n : ℕ) (p : Pages) (w : World) (x : ℝ) :=
  ∃ f : ℕ → ℝ, (∀ k < n, Means (value (page D k) w) (p k) (f k)) ∧
    ∑ k ∈ range n, f k = x

def Gives (D : Index) (n : ℕ) (p : Pages) (x : World → ℝ) :=
  ∀ᶠ w in large, Amount D n p w (x w)

def empty : Pages := fun _ => blank
def join (a b : Pages) : Pages := fun k => sumR (a k) (b k)
def times (c : ℤ) (a : Pages) : Pages := fun k => mulR c (a k)

variable {a b : Pages} {z u : ℝ}

theorem Amount.add (ha : Amount D n a w z) (hb : Amount D n b w u) :
    Amount D n (join a b) w (z+u) := by
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hb
  exact ⟨fun i => f i+g i,fun i hi => (hf i hi).add (hg i hi),sum_add_distrib⟩

theorem Amount.mul (ha : Amount D n a w z) (c : ℤ) :
    Amount D n (times c a) w ((c:ℝ)*z) := by
  obtain ⟨f,hf,rfl⟩ := ha
  exact ⟨fun i => (c:ℝ)*f i,fun i hi => (hf i hi).mul c,(mul_sum ..).symm⟩

theorem Amount.done (ha : Amount D n a w z) (h : Verified (closed ∘ a) 0 n) : z = 0 := by
  obtain ⟨f,hf,rfl⟩ := ha
  refine sum_eq_zero fun i hi => (hf i (mem_range.mp hi)).done ?_
  exact h i (Nat.zero_le _) (by simpa using mem_range.mp hi)

theorem zero_gives (D n) : Gives D n empty (fun _ => 0) :=
  Eventually.of_forall fun _ => ⟨fun _ => 0,fun _ _ => means_blank,by simp⟩

theorem Gives.add (ha : Gives D n a x) (hb : Gives D n b y) :
    Gives D n (join a b) (fun w => x w + y w) := by
  filter_upwards [ha,hb] with w h h' using h.add h'

theorem Gives.mul (ha : Gives D n a x) (c : ℤ) :
    Gives D n (times c a) (fun w => (c:ℝ)*x w) :=
  ha.mono fun _ h => h.mul c

structure Slice where
  labels : Index
  terms : ℕ → ℤ
  offset : Index

def rowIndex (D : Index) (s : Slice) : Option Index → Index
  | none => D ∘ s.labels
  | some E => E

def above (D : Index) (s : Slice) (k i : ℕ) : Option Index → Bool
  | none => Nat.beq (Nat.shiftRight (s.labels i) 9) k
  | some E => Nat.beq (E i) (D (Nat.add (Nat.mul 512 k) (Nat.land (s.labels i) 511)))

def localLine (D : Index) (s : Slice) (E : Option Index) (k : ℕ) : ℕ → Report
  | 0 => blank
  | j+1 =>
    let i := Nat.add (s.offset k) j
    sumR (testR (above D s k i E) (monomial i (s.terms i))) (localLine D s E k j)

def wideLine (s : Slice) (k : ℕ) : ℕ → Report
  | 0 => blank
  | j+1 =>
    let i := Nat.add (s.offset k) j
    sumR (monomial (Nat.land (s.labels i) 511) (s.terms i)) (wideLine s k j)

def span (s : Slice) (k : ℕ) := Nat.sub (s.offset (Nat.succ k)) (s.offset k)
def spread (s : Slice) : Pages := fun k => wideLine s k (span s k)

def gathered (D : Index) (s : Slice) (E : Option Index) : ℕ → Report
  | 0 => blank
  | k+1 => sumR (localLine D s E k (span s k)) (gathered D s E k)

def agrees (D : Index) (n : ℕ) (s : Slice) (E : Option Index) (r : Report) :=
  closed (sumR r (mulR (-1) (gathered D s E n)))

theorem above_ok {s E} (h : above D s k i E) :
    rowIndex D s E i = page D k (Nat.land (s.labels i) 511) := by
  cases E with
  | some E => exact Nat.beq_eq.mp h
  | none =>
    simp only [above,Nat.beq_eq] at h
    change (s.labels i >>> 9) = k at h
    rw [Nat.shiftRight_eq_div_pow] at h
    change D (s.labels i) = D (512*k + (s.labels i &&& 511))
    rw [show 511 = 2^9-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    rw [← h,show 512 = 2^9 from rfl,Nat.div_add_mod]

def subtotal (D : Index) (s : Slice) (w : World) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 =>
    let i := Nat.add (s.offset k) j
    (s.terms i:ℝ) * value (page D k) w (Nat.land (s.labels i) 511) + subtotal D s w k j

theorem localLine_ok (D s E w k j) :
    Means (value (rowIndex D s E) w) (localLine D s E k j) (subtotal D s w k j) := by
  induction j with
  | zero => exact means_blank
  | succ j ih =>
    apply Means.add _ ih
    apply Means.test
    intro h
    have he := above_ok h
    let i := Nat.add (s.offset k) j
    have hh := means_mono (q:=value (rowIndex D s E) w) i (s.terms i)
    simp only [value,i,he] at hh
    exact hh

theorem wideLine_ok (D s w k j) :
    Means (value (page D k) w) (wideLine s k j) (subtotal D s w k j) := by
  induction j with
  | zero => exact means_blank
  | succ j ih => exact (means_mono _ _).add ih

theorem gathered_ok (D s E w n) :
    Means (value (rowIndex D s E) w) (gathered D s E n)
      (∑ k ∈ range n, subtotal D s w k (span s k)) := by
  induction n with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ k ih =>
    rw [sum_range_succ,add_comm (∑ i ∈ range k, subtotal D s w i (span s i))]
    exact (localLine_ok D s E w k (span s k)).add ih

theorem relocate {s E r} (h : Comes (rowIndex D s E) r x) (he : agrees D n s E r) :
    Gives D n (spread s) x := by
  filter_upwards [h] with w hw
  have hz := (hw.add ((gathered_ok D s E w n).mul (-1))).done he
  exact ⟨_,fun k _ => wideLine_ok D s w k (span s k),by push_cast at hz; linarith⟩

end XY.Square.Dots.Atlas
