module

public import XXZ.RouteErase

/-!
# Equivariance and uniform estimates for closed-walk costs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Route

open Finset

variable {I : Type} [DecidableEq I] {d : I → I → ℝ} {x y z : I} {S T : Finset I} {r s : ℝ}

theorem Walk.map {p : Equiv.Perm I} (hp : ∀ x y, d (p x) (p y) = d x y)
    (w : Walk d x y S r) : Walk d (p x) (p y) (p.finsetCongr S) r := by
  induction w with
  | stay a =>
    simpa [Equiv.finsetCongr_apply] using (Walk.stay (d := d) (p a))
  | @step b c A u a w ih =>
    simpa [Equiv.finsetCongr_apply,hp] using ih.step (p a)

variable [Nonempty I]

theorem renamed (h : Travel d) {p : Equiv.Perm I} (hp : ∀ x y, d (p x) (p y) = d x y)
    (S : Finset I) : cost d (p.finsetCongr S) = cost d S := by
  have le (q : Equiv.Perm I) (hq : ∀ x y, d (q x) (q y) = d x y)
      (T : Finset I) : cost d (q.finsetCongr T) ≤ cost d T := by
    refine le_csInf (available _ _) ?_
    rintro r ⟨x,A,w,hw⟩
    exact walk_le h (w.map hq) (map_subset_map.mpr hw)
  refine (le p hp S).antisymm ?_
  have he (x y) : d (p.symm x) (p.symm y) = d x y := by
    simpa using (hp (p.symm x) (p.symm y)).symm
  have ht := le p.symm he (p.finsetCongr S)
  rw [show p.symm.finsetCongr (p.finsetCongr S) = S from p.finsetCongr.symm_apply_apply S] at ht
  exact ht

theorem small (h : Travel d) {u : ℝ} (x : I) (hs : ∀ y ∈ S, d x y ≤ u)
    (hp : 1 ≤ u) : cost d (insert x S) ≤ (u*u)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [single h]
  | @insert y S hy ih =>
    have hi := ih (fun z hz => hs z (mem_insert_of_mem hz))
    rw [card_insert_of_notMem hy,pow_succ',show insert x (insert y S) = {x,y} ∪ insert x S by
      ext; simp]
    refine (glue h (x := x) (by simp) (by simp)).trans ?_
    have hj := hs y (mem_insert_self ..)
    have hl : cost d {x,y} ≤ u*u := (pair h x y).trans
      (mul_le_mul hj (by rw [h.reverse]; exact hj) (h.pos ..).le (zero_le_one.trans hp))
    exact mul_le_mul hl hi (pos h _).le (by nlinarith)

theorem sum_ratio [Fintype I] (h : Travel d) {D : ℝ} (hd : ∀ x, ∑ e, 16 / d x e ≤ D)
    (hs : S.Nonempty) : ∑ e, cost d S / cost d (insert e S) ≤ D * S.card := by
  refine (sum_le_sum (fun e _ => (div_le_iff₀ (pos h _)).mpr (erase h hs e))).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun x _ => hd x)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end XY.Square.Walls.Route
