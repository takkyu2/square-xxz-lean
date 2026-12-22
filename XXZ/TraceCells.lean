module

public import XXZ.TraceEven

/-!
# Enumeration and integer pricing of the three odd filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum
open Ledger Factor

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Dots.Index} {l : List Term} {u v : ℕ} {C : Chart}

def sideList (n : ℕ) := (List.range (2*n+1)).map fun (i : ℕ) => (i:ℤ)-n
def cells (n : ℕ) :=
  (sideList n ×ˢ sideList n).filter fun z => decide (SwapTail.count z ≤ n)

theorem side_ok (n) : (sideList n).Nodup := by
  unfold sideList
  apply List.nodup_range.map
  exact fun i j he => Nat.cast_injective (R:=ℤ) (sub_left_inj.mp he)

theorem cell_ok (n) : (cells n).Nodup := by
  exact ((side_ok n).product (side_ok n)).filter _

theorem side_mem (a : ℤ) (n : ℕ) : a ∈ sideList n ↔ -(n:ℤ) ≤ a ∧ a ≤ n := by
  simp only [sideList,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  intro h
  exact ⟨(a+n).toNat,by omega,by omega⟩

theorem cell_mem (n : ℕ) : (cells n).toFinset = disc n := by
  ext ⟨x,y⟩
  rw [List.mem_toFinset,cells,List.mem_filter,List.mem_product,side_mem,side_mem,decide_eq_true_eq,
    mem_disc]
  unfold SwapTail.count
  omega

theorem cell_sum (n) (f : Cell → ℝ) : Dots.total (cells n) f = ∑ z ∈ disc n, f z := by
  rw [Dots.total,← List.sum_toFinset _ (cell_ok n),cell_mem]

def common : ℤ := 25 * tableDen * Bank^2

theorem common_pos : 0 < common := by
  have h : 0 < tableDen := by exact_mod_cast table_pos
  unfold common Bank
  positivity

def price (T : Chart) (s : ℕ) (z : Cell) :=
  -(Ledger.mirror T s z.1.natAbs z.2.natAbs) / common

def oddReport (l : List Term) (T : Chart) (s n : ℕ) :=
  collect (fun z => purchase l n z (price T s z * 2^(5-n))) (cells n)

def oddSum (T : Chart) (M : Moments) (s n : ℕ) :=
  ∑ z ∈ disc n, (price T s z:ℝ) * M n z

theorem Covers.odd (h : Covers D l) (T : Chart) (s n : ℕ) (hn : n ≤ 5) :
    Comes D (oddReport l T s n) (fun w => 384 * oddSum T (profile w) s n) := by
  have he (w) : 384 * oddSum T (profile w) s n =
      Dots.total (cells n) (fun z => 384 * ((price T s z:ℝ) * profile w n z)) := by
    rw [cell_sum,oddSum,mul_sum]
  simp only [he,oddReport]
  apply collect_ok (f:=fun w z => 384 * ((price T s z:ℝ) * profile w n z))
  exact fun z _ => h.unit hn z _

end XY.Square.Bands.Spins
