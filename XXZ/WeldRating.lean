module

public import XXZ.WeldCount

/-!
# Per-column horizontal and vertical terms of the strip lower bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Blocks

variable {w h : ℕ} {s t : Tape (Bar w)} {f : Trial (Bar w)}

namespace Trial

variable {X : Type} [AddCommGroup X]

def seamH (g : Trial X) (U : Finset X) (i : ℕ) (x : X) :=
  ∑ y ∈ U, g.cross i y (mark i x) (mark i x)

def seamV (g : Trial X) (U : Finset X) (i j : ℕ) (x : X) :=
  2 * ∑ y ∈ U, g.cross i y (send i j x) (mark i (-x))

def along (g : Trial X) (U : Finset X) (h : ℕ) (x : X) :=
  (∑ i ∈ Ico 1 h, 2*g.jump (mark i x)) + g.seamH U 0 x + g.seamH U h x

def inward (g : Trial X) (U : Finset X) (h : ℕ) (x : X) :=
  (∑ i ∈ Ico 1 (h-1), 2*g.jump (send i (i+1) x)) + g.seamV U 0 1 x + g.seamV U h (h-1) x

theorem along_nn (g : Trial X) (U h x) : 0 ≤ g.along U h x :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (g.jump_nn _))
    (sum_nonneg fun _ _ => g.cross_nn _ _ _ _)) (sum_nonneg fun _ _ => g.cross_nn _ _ _ _)

theorem inward_nn (g : Trial X) (U h x) : 0 ≤ g.inward U h x :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (g.jump_nn _))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => g.cross_nn _ _ _ _)))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => g.cross_nn _ _ _ _))

end Trial

namespace Menu

variable {X : Type} [AddCommGroup X] (M : Menu X) (g : Trial X)

def subtotal (h : ℕ) :=
  (∑ i ∈ Ico 1 h, M.pop g i) + M.pop g 0 / 2 + M.pop g h / 2

theorem total (h : ℕ) : M.score g h = M.subtotal g h +
    (∑ x ∈ M.horiz, g.along M.rows h x) + ∑ x ∈ M.units, g.inward M.rows h x := by
  simp only [score,center,line,link,rim,rimH,rimV,subtotal,Trial.along,Trial.inward,
    Trial.seamH,Trial.seamV,mul_sum,sum_add_distrib]
  rw [sum_comm (s := M.horiz) (t := Ico 1 h),
    sum_comm (s := M.units) (t := Ico 1 (h-1))]
  ring

end Menu

theorem dot_inj : Function.Injective (dot (w := w)) := by
  intro i j he
  by_contra h
  have e := congrFun he i
  simp [dot,h] at e

theorem right_inj : Function.Injective (right (w := w)) := by
  intro i j he
  by_contra h
  have e := congrFun he i.castSucc
  simp [right,dot,h,show i.castSucc ≠ i.succ by simp [Fin.ext_iff]] at e
  split at e <;> norm_num at e

def rating (f : Trial (Bar w)) (h : ℕ) (i : Fin w) :=
  f.along (allRows w) h (right i) + f.inward (allRows w) h (dot i.castSucc)

theorem rate_nn (f : Trial (Bar w)) (h) (i : Fin w) : 0 ≤ rating f h i :=
  add_nonneg (f.along_nn _ _ _) (f.inward_nn _ _ _)

theorem ratings (c : ℝ) : (menu w c).subtotal f h + ∑ i, rating f h i ≤ (menu w c).score f h := by
  rw [Menu.total]
  dsimp only [menu,rating]
  rw [sum_image right_inj.injOn,sum_image dot_inj.injOn,Fin.sum_univ_castSucc
    (fun i => f.inward (allRows w) h (dot i)),sum_add_distrib]
  linarith only [f.inward_nn (allRows w) h (dot (Fin.last w))]

end XY.Square.Weld
