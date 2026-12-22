module

public import XXZ.WeldHop

/-!
# Comparison with all horizontal and vertical bonds of a tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Blocks

variable {w h : ℕ} {s t : Tape (Bar w)} {f : Trial (Bar w)}

def count (x : Bar w) : ℝ := ∑ i, if x i = 1 then 1 else 0

def menu (w : ℕ) (c : ℝ) : Menu (Bar w) where
  rows := allRows w
  price := fun x => c * count x
  horiz := univ.image right
  units := univ.image dot

def rowN (f : Trial (Bar w)) (j : Fin (h+2)) :=
  ∑ i : Fin (w+1), pair (pureMoments (state f h)) (i,j) (i,j)

def movement (f : Trial (Bar w)) (b : Bool) (j : Fin (h+2)) :=
  ∑ i : Fin (w+1), 2 * pair (tile (state f h)) (origin (i,j)) (origin (i,j) + step b)

theorem count_nn (x : Bar w) : 0 ≤ count x :=
  sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem move_nn (f : Trial (Bar w)) (b) (j : Fin (h+2)) : 0 ≤ movement f b j :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (pair_positive (positive _ _) _ _)

theorem rowN_nn (f : Trial (Bar w)) (j : Fin (h+2)) : 0 ≤ rowN f j := by
  refine sum_nonneg fun i _ => ?_
  rw [number_pair]
  exact sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

theorem pop_sum (hl : f.Legal) (j) (c : ℝ) :
    (menu w c).pop f j = ∑ s ∈ f.live, c * count (s j) * (f.amp s)^2 := by
  simp only [Menu.pop,menu,Trial.row_eq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have he := Trial.all_rows hl s hs j
  simp [he,mul_comm]

theorem pop_eq (hf : f.Fits h) (hl : f.Legal) (j : Fin (h+2)) (c : ℝ) :
    (menu w c).pop f j.val = c * rowN f j := by
  rw [pop_sum hl,rowN]
  simp only [population hf hl]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [count,← sum_mul,mul_assoc]

theorem horizontal (hf : f.Fits h) (hl : f.Legal) (j : Fin (h+2)) (c : ℝ) :
    (menu w c).line f j.val ≤ c * rowN f j + movement f false j := by
  rw [Menu.line,pop_eq hf hl]
  refine add_le_add le_rfl ?_
  unfold movement
  rw [Fin.sum_univ_castSucc]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (pair_positive (positive _ _) _ _))
  dsimp only [menu]
  refine (mul_le_mul_of_nonneg_left
    (sum_image_le_of_nonneg (fun _ _ => f.jump_nn _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bridge_h hf hl i j) (by norm_num)

theorem vertical (hf : f.Fits h) (hl : f.Legal) (j : Fin (h+2)) (hj : j.val+1 < h+2) (c : ℝ) :
    (menu w c).link f j.val (j.val+1) ≤ movement f true j := by
  dsimp only [Menu.link,menu,movement]
  refine (mul_le_mul_of_nonneg_left
    (sum_image_le_of_nonneg (fun _ _ => f.jump_nn _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bridge_v hf hl i j hj) (by norm_num)

theorem rows_subset {n m : ℕ} (hn : n ≤ m) (F : ℕ → ℝ) (G : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ G i) (hs : ∀ i : Fin m, i.val < n → F i.val ≤ G i) :
    ∑ i ∈ Ico 1 n, F i ≤ ∑ i, G i := by
  rw [sum_fin_eq_sum_range]
  refine le_trans (b := ∑ i ∈ Ico 1 n, if hi : i < m then G ⟨i,hi⟩ else 0) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have he := (mem_Ico.mp hi).2
    rw [dite_eq_left (he.trans_le hn)]
    exact hs ⟨i,he.trans_le hn⟩ he
  refine sum_le_sum_of_subset_of_nonneg (fun i hi =>
    mem_range.mpr ((mem_Ico.mp hi).2.trans_le hn)) ?_
  intro i hi _
  rw [dite_eq_left (mem_range.mp hi)]
  exact h0 _

end XY.Square.Weld
