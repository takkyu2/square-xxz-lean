module

public import XXZ.LoomLengths

/-!
# Local labels, nonempty cylinder contexts and the one-step payment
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

set_option exponentiation.threshold 1024

variable (L : Line)
def fromEnd (n : ℕ) (i : Fin n) := L.fromCol i
def toEnd (n : ℕ) (i : Fin n) := L.toCol i

def rules (n k : ℕ) :=
  distinct n L.fromCol && distinct n L.toCol && p.isH L n k &&
    Test.each n fun i => p.display (L.fromCol i) k == 1

theorem rules_ok (hk : k < 9) (hr : p.rules L n k) :
    Lower p.display k (fromEnd L n) (toEnd L n) := by
  simp only [rules,Bool.and_eq_true] at hr
  exact ⟨distinct_ok hr.1.1.1,distinct_ok hr.1.1.2,
    fun i => eq_of_beq (Test.each_iff.mp hr.2 i),p.isH_ok L hk hr.1.2⟩

def inhabited (k : ℕ) (l : Wing ℤ) := Nonempty (Port p.display k l)

theorem inhabit {a b c : Site} (l : Wing ℤ)
    (hh : p.display a k = l.1 ∧ p.display b k = l.2.1 ∧ p.display c k = l.2.2) :
    p.inhabited k l :=
  ⟨(⟨a,hh.1⟩,⟨b,hh.2.1⟩,⟨c,hh.2.2⟩)⟩

def sentCost (t z m P Q A : ℝ) :=
  2*z*A - z^2 * weigh t (P+8*m) (Q+8*m) / 2

variable (h : ∀ i : Site, p.Suitable i)

theorem selected {l r : Wing ℤ} {m P Q A t z e : ℝ}
    (hs : (p.bundle h).Ready) (hn : 0 < n) (hk : k < 9) (hr : p.rules L n k)
    (hl : p.inhabited k l) (hq : p.inhabited k r)
    (hm : (p.bundle h).m = m)
    (hP : massH (p.bundle h) p.display k l r 1 0 = P)
    (hQ : massH (p.bundle h) p.display k r l 1 0 = Q)
    (hA : p.earns h L n k l r = A)
    (ht : 0 < t) (he : e ≤ sentCost t z m P Q A) :
    (p.bundle h).Cell p.display k (hop k) (hop k) (rowH l r 1 0) e := by
  obtain ⟨a⟩ := hl
  obtain ⟨b⟩ := hq
  let j : Fin n := ⟨0,hn⟩
  refine along_ok (p.bundle h) hs (p.rules_ok L hk hr)
    ((j,j),a,b) ht (a:=z) ?_
  rw [along,massH_flip _ _ _ l r 0 1,hP,hQ,hm]
  rw [← hA] at he
  exact he

end Board

end XY.Square.Weld.Loom
