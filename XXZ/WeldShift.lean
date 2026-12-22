module

public import XXZ.WeldWindow

/-!
# Shifting an occupation increment from a short word into a long strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Frame

variable {p : RailSystem α I} {N l : ℕ} (F : Frame p n N l)

def Lies (l : ℕ) (a : Bar (n+1)) (A : Bar (N+1)) :=
  (∀ (i : Fin (n+1)) (j : Fin (N+1)), j.val = l+i.val → A j.castSucc = a i.castSucc) ∧
  (∀ j : Fin (N+1), j.val < l ∨ l+n < j.val → A j.castSucc = 0) ∧
  A (Fin.last (N+1)) = 0

def Translates (l : ℕ) (u : Tape (Bar (n+1))) (U : Tape (Bar (N+1))) :=
  ∀ k, Lies l (u k) (U k)

theorem dot_lies {i : Fin (n+1)} {j : Fin (N+1)} (hj : j.val = l+i.val) :
    Lies l (dot i.castSucc) (dot j.castSucc) := by
  refine ⟨fun k r hr => ?_,fun r hr => ?_,?_⟩
  · have he : r = j ↔ k = i := by simp only [Fin.ext_iff]; omega
    simp [dot,he]
  · simp [dot,show r ≠ j by intro e; subst r; omega]
  simp [dot,Fin.ext_iff]; omega

theorem lies_add {a b : Bar (n+1)} {A B : Bar (N+1)} (ha : Lies l a A) (hb : Lies l b B) :
    Lies l (a+b) (A+B) := by
  refine ⟨fun i j e => ?_,fun j e => ?_,?_⟩
  · simp [ha.1 i j e,hb.1 i j e]
  · simp [ha.2.1 j e,hb.2.1 j e]
  simp [ha.2.2,hb.2.2]

theorem lies_neg {a : Bar (n+1)} {A : Bar (N+1)} (ha : Lies l a A) : Lies l (-a) (-A) := by
  refine ⟨fun i j e => ?_,fun j e => ?_,?_⟩
  · simp [ha.1 i j e]
  · simp [ha.2.1 j e]
  simp [ha.2.2]

theorem right_lies {i : Fin n} {j : Fin N} (hj : j.val = l+i.val) :
    Lies l (right i.castSucc) (right j.castSucc) := by
  rw [right,right,Fin.succ_castSucc,Fin.succ_castSucc]
  exact lies_add (lies_neg (dot_lies (i := i.castSucc) (j := j.castSucc) hj))
    (dot_lies (i := i.succ) (j := j.succ) (by simp; omega))

theorem mark_shift {a : Bar (n+1)} {A : Bar (N+1)} (ha : Lies l a A) (k) :
    Translates l (mark k a) (mark k A) := by
  intro j
  by_cases e : j = k
  · simpa only [mark,ite_eq_left e] using ha
  simp [mark,e,Lies]

theorem send_shift {a : Bar (n+1)} {A : Bar (N+1)} (ha : Lies l a A) (j k) :
    Translates l (send j k a) (send j k A) := by
  intro i
  exact lies_add (mark_shift (lies_neg ha) j i) (mark_shift ha k i)

theorem replace_at (b : α → ℕ → ℤ) {s t : Rail α n} {u : Tape (Bar (n+1))}
    {U : Tape (Bar (N+1))} (hu : Translates l u U)
    (he : showRow b t = showRow b s + u) (x) :
    showRow b (F.cut (x,t)) = showRow b (F.cut (x,s)) + U := by
  funext k j
  simp only [Pi.add_apply]
  induction j using Fin.lastCases with
  | last => simp [show_blank,(hu k).2.2]
  | cast j =>
    rw [show_at,show_at]
    by_cases ho : j.val < l ∨ l+n < j.val
    · rw [(hu k).2.1 j ho,F.fixed x t s j ho,add_zero]
    let i : Fin (n+1) := ⟨j.val-l,by omega⟩
    have hi : j.val = l+i.val := by dsimp [i]; omega
    rw [F.read x t i j hi,F.read x s i j hi,(hu k).1 i j hi]
    have h' := congrFun (congrFun he k) i.castSucc
    simpa only [Pi.add_apply,show_at] using h'

end Frame

end XY.Square.Weld
