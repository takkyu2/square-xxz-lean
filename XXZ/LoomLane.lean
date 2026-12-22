module

public import XXZ.LoomAlong

/-!
# Weighted transfers with bounded column and virtual index sums
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

set_option exponentiation.threshold 1024

def budget (a : ℕ) := space 32 a (a+40) && space (a+40) 32 (a+80) &&
  decide ((89:ℤ)*offset (a+80) < offset (a+96))

def sheet (a : ℕ) (x y z : Rows) : List ℤ :=
  if x.isEmpty || z.isEmpty || y.isEmpty then List.replicate 19 0
  else extend (a+80) (a+96) 19 5
    (mult 19 (a+40) 32 (a+80) (mult 19 32 a (a+40) x y) z)

def asBlock (a : ℕ) (y : Rows) := if y = [] then (0 : ZM 19) else block 19 a y

theorem sheet_ok (hb : budget a) (hx : sized x) (hy : sized y) (hz : sized z) :
    Encodes (a+96) (sheet a x y z) (link 19 x * asBlock a y * link 19 z) ∧
    ∀ i j, |(link 19 x * asBlock a y * link 19 z) i j| ≤ (offset (a+80):ℤ) := by
  rw [budget,Bool.and_eq_true,Bool.and_eq_true] at hb
  by_cases he : x = [] ∨ z = [] ∨ y = []
  · have hh : sheet a x y z = List.replicate 19 0 := by
      rcases he with h|h|h <;> simp [sheet,h]
    rw [hh,show link 19 x * asBlock a y * link 19 z = 0 by
      rcases he with h|h|h <;> simp [h,link,asBlock]]
    exact ⟨Encodes.zero ..,fun _ _ => by rw [Matrix.zero_apply,abs_zero]; exact Int.natCast_nonneg _⟩
  push Not at he
  obtain ⟨he,hz',hy'⟩ := he
  have ht := mult_ok hb.1.1 (by decide : 19 ≤ 32) (hx he) (hy hy')
  have hv := mult_ok hb.1.2 (by decide) ht.1 (hz hz')
  rw [sheet,ite_eq_right (show ¬(x.isEmpty || z.isEmpty || y.isEmpty) by simp [he,hz',hy']),
    link,link,asBlock,ite_eq_right he,ite_eq_right hz',ite_eq_right hy',← ht.2,← hv.2]
  exact ⟨Encodes.extend (by omega : 0 < a+80) (by omega : a+80 ≤ a+96) (d:=5)
    (by decide : 19 ≤ 2^5) hv.1,matrix_bound (by omega : 0 < a+80) _⟩

theorem assemble (h : budget a) (hn : n ≤ 89) (T : ℕ → List ℤ) (A : ℕ → ZM 19)
    (ht : ∀ i : Fin n, Encodes (a+96) (T i) (A i) ∧
      ∀ x y, |A i x y| ≤ (offset (a+80) : ℤ)) :
    (finish (a+96) 19 (combine 19 n T)).length = 19 ∧
    block 19 (a+96) (finish (a+96) 19 (combine 19 n T)) =
      ∑ i : Fin n, A i := by
  have hv := combine_ok (n:=n) T A (fun i hi => (ht ⟨i,hi⟩).1)
  refine ⟨finish_length hv,hv.finish (by omega) ?_⟩
  intro x y
  rw [Matrix.sum_apply]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt
    (sum_le_sum (fun i _ => (ht i).2 x y)) ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [budget,Bool.and_eq_true] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (n:ℤ) ≤ 89 by exact_mod_cast hn) (by positivity)) (of_decide_eq_true h.2)

end XY.Square.Weld.Loom
