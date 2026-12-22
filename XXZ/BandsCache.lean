module

public import XXZ.BandsUnroll

/-!
# A shared table of control values and exact quadrature numerators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def coord (q p i : ℕ) := (raw 128 q (26*p+i) : ℤ)-2^127

def node (q p i : ℕ) := (raw 164 (q >>> 16640) (6*p+i) : ℤ)-2^163

def subnode (i : ℕ) : Mark := ⟨i%17,by omega⟩

def quadSum (n I p k : ℕ) :=
  (qFactor (tap p):ℤ)*isum 17 (fun j => qNumer (tap p) (subnode j)*markInt n I k (subnode j))

theorem quadSum_eq (n I k : ℕ) (p : Tap) : quadSum n I p.val k = avgInt n I p k := by
  rw [quadSum,tap_val,isum_eq,avgInt,← Fin.sum_univ_eq_sum_range]
  have he (j : Mark) : subnode j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [he]

def cacheTest (n I q : ℕ) :=
  (List.range 5).all fun p =>
    (List.range 26).all (fun i => coord q p i == ctrlInt n I (tap p) i) &&
    (List.range 6).all (fun i => node q p i == quadSum n I p i)

structure Cached (n I q : ℕ) : Prop where
  ctrl : ∀ p : Tap, ∀ i < 26, coord q p.val i = ctrlInt n I p i
  avg : ∀ p : Tap, ∀ i < 6, node q p.val i = avgInt n I p i

theorem cache_of_test {q : ℕ} (h : cacheTest n I q) : Cached n I q := by
  simp only [cacheTest,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  constructor
  · intro p i hi
    simpa only [tap_val] using (h _ p.isLt).1 _ hi
  · intro p i hi
    simpa only [quadSum_eq] using (h _ p.isLt).2 _ hi

def rowWest (A : Rows) (q p : ℕ) := west A (coord q p)
def rowEast (q p : ℕ) := east (coord q p)
def quadrature (w q p : ℕ) := rowPack w 6 (node q p)

theorem Cached.west {q : ℕ} (h : Cached n I q) (A : Rows) : WestExact A n I (rowWest A q) := by
  intro p
  rw [rowWest,Ledger.west,Ledger.west,isum_eq,isum_eq]
  exact sum_congr rfl fun i hi => by rw [h.ctrl _ _ (mem_range.mp hi)]

theorem Cached.east {q : ℕ} (h : Cached n I q) : EastExact n I (rowEast q) := by
  intro p
  rw [rowEast,Ledger.east,Ledger.east,isum_eq,isum_eq]
  exact sum_congr rfl fun i hi => by rw [h.ctrl _ _ (mem_range.mp hi)]

theorem Cached.quad {q : ℕ} (h : Cached n I q) (w : ℕ) (p : Tap) :
    quadrature w q p.val = rowPack w 6 (avgInt n I p) := by
  rw [quadrature,rowPack,rowPack,isum_eq,isum_eq]
  exact sum_congr rfl fun i hi => by rw [h.avg _ _ (mem_range.mp hi)]

end XY.Square.Bands.Ledger
