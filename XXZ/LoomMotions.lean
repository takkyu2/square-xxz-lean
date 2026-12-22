module

public import XXZ.LoomPicture

/-!
# Verifying a local change for all unobserved high parts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open XY.Square.Weld.Frame

variable {L R : StripLabels} {l r : Wing ℤ} {f : Chart} {P : Words} {u : Tape ℤ}


def changes (f : Chart) (u : Tape ℤ) (x y : Visible) :=
  x.2 == y.2 && Test.each 13 fun h => Test.each 9 fun t =>
    p.readAll (f y.1 (highAt h)) t == p.readAll (f x.1 (highAt h)) t + u t

def steps (n d : ℕ) (L R : StripLabels) (P : Words) (f : Chart) (u : Tape ℤ) :=
  Test.each n fun i => (Nat.blt i d || Nat.ble n (P i)) ||
    p.changes f u (L.visible R i) (L.visible R (P i))

theorem shifted (x y : Visible) (hx : p.changes f u x y)
    (hc : ∀ a i, 8 < i → p.readAll a i = 0) (hu : ∀ i, 8 < i → u i = 0)
    (h : High) (t : ℕ) :
    p.readAll (f y.1 h) t = p.readAll (f x.1 h) t + u t := by
  by_cases ht : t < 9
  · rw [changes,Bool.and_eq_true] at hx
    have he := Test.each_iff.mp (Test.each_iff.mp hx.2 h) ⟨t,ht⟩
    have hh : highAt h.val = h := Fin.ext (Nat.mod_eq_of_lt h.isLt)
    exact eq_of_beq (by rwa [hh] at he)
  rw [hc _ t (by omega),hc _ t (by omega),hu t (by omega),add_zero]

theorem differs (x y : Visible) (hx : p.changes f u x y)
    (hc : ∀ a i, 8 < i → p.readAll a i = 0) (hu : ∀ i, 8 < i → u i = 0)
    (c : Surround p.display k l r) :
    showRow p.readAll (seen f y c) = showRow p.readAll (seen f x c) + bump u := by
  have h : x.2 = y.2 := by simp only [changes,Bool.and_eq_true,beq_iff_eq] at hx; exact hx.1
  funext t j
  have hs := p.shifted x y hx hc hu c.1 t
  fin_cases j <;> simp [seen,rowV,showRow,bump,Fin.castSucc,hs,h]

theorem local_move (s : Rail Wide 6) (hz : rowAt p.readAll k s = rowV l r 1)
    (hk : p.Painted k f) (h : shows n d l r L R)
    (hp : Paired n d P) (ht : p.steps n d L R P f u)
    (hc : ∀ a i, 8 < i → p.readAll a i = 0) (hu : ∀ i, 8 < i → u i = 0)
    (hm : u k = -1) :
    Frame.Local p.readAll (windowV (b:=p.display) (k:=k) (l:=l) (r:=r) f (assigned L R n))
      s (above d) k (bump u) (moves hp) := by
  constructor
  · exact fun e he => (mem_filter.mp he).2.1
  · intro c i
    have hh := p.render hk h c i
    split
    next hv => rw [ite_eq_left hv] at hh; exact same_show (hh.trans hz.symm)
    next hv =>
      rw [ite_eq_right hv] at hh
      funext j
      induction j using Fin.lastCases with
      | last => rw [Pi.add_apply,show_blank,show_blank]; simp [bump]
      | cast j =>
        rw [Pi.add_apply,show_at,show_at]
        exact (congrFun hh j).trans ((vertical_bit hm l r j).symm.trans
          (congrArg (· + _) (congrFun hz j).symm))
  intro c e he
  have hs := (mem_filter.mp he).2
  have hm : d ≤ e.1.val := Nat.ble_eq.mp hs.1
  have ha := Test.each_iff.mp ht e.1
  simp only [Bool.or_eq_true,Nat.blt_eq,not_lt.mpr hm,hs.2,Nat.ble_eq,
    not_le.mpr e.2.isLt,false_or] at ha
  exact p.differs _ _ ha hc hu c

end Board

end XY.Square.Weld.Loom
