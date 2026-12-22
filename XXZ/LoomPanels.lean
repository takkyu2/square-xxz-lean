module

public import XXZ.LoomMosaic

/-!
# Every matrix entry belongs to one of the 36 ordered rectangles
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

open Contraction
open SquareBand.Gram


variable {X Y : PackTable} {H : Words} {P : Plan} {L R : StripLabels} {i j : ℕ}


def testFn (g : ℕ → ℕ → ℕ → ℕ → ℤ) (H : Words) (A B : BlockPlan) (z w : ℕ) :=
  g (A.x + z/B.p) (B.x + z%B.p) (A.y + w/B.q) (B.y + w%B.q) / 2^69 ==
    level H (A.pos (z/B.p) (w/B.q)) (B.pos (z%B.p) (w%B.q))

def TestPair (g : ℕ → ℕ → ℕ → ℕ → ℤ) (H : Words) (A B : BlockPlan) :=
  Area (testFn g H A B) 0 (A.p*B.p) 0 (A.q*B.q)

theorem useFn (g : ℕ → ℕ → ℕ → ℕ → ℤ) (hi : Recorded P L R i) (hj : Recorded P L R j)
    (h : TestPair g H (P.cell (P.loc i).code) (P.cell (P.loc j).code)) :
    g (L.lookup i) (L.lookup j) (R.lookup i) (R.lookup j) / 2^69 = level H i j := by
  have ht := h _ (Nat.zero_le _) (pos_lt hi.a hj.a) _ (Nat.zero_le _) (pos_lt hi.b hj.b)
  simp only [testFn,beq_iff_eq] at ht
  rw [(div_mod _ hj.a).1,(div_mod _ hj.a).2,(div_mod _ hj.b).1,
    (div_mod _ hj.b).2,hi.x,hi.y,hj.x,hj.y,hi.pos,hj.pos] at ht
  exact ht

theorem Panel.eq (hi : Recorded P L R i) (hj : Recorded P L R j)
    (h : Panel X Y H (P.cell (P.loc i).code) (P.cell (P.loc j).code)) :
    rawCross X Y L R i j / 2^69 = level H i j :=

  useFn (fun x x' y y' => contribution (view X x x') (view Y y y')) hi hj h

def Panels (X Y : PackTable) (H : Words) (P : Plan) :=
  ∀ i j : Fin 8, j ≤ i → Panel X Y H (P.cell i) (P.cell j)

def Nearby (A : RM n) (H : Words) :=
  ∀ i j : Fin n, |A i j - (level H i j : ℝ)/2^69| ≤ precision

theorem Panels.close {A : RM n} (hp : Panels X Y H P)
    (hr : Test.each n (P.good L R)) (ha : A.PosSemidef)
    (he : ∀ i j : Fin n, |A i j - (rawCross X Y L R i j : ℝ)/2^138| ≤ 3/10^19) :
    Nearby A H := by
  have ho (i j : Fin n) (hle : (P.loc j).code ≤ (P.loc i).code) :
      |A i j - (level H i j : ℝ)/2^69| ≤ precision := by
    have hi := recorded hr i
    have hj := recorded hr j
    have ht := hp ⟨_,hi.code⟩ ⟨_,hj.code⟩ hle
    rw [← Panel.eq hi hj ht]
    exact crossing_close (he i j)
  intro i j
  rcases le_total (P.loc j).code (P.loc i).code with hl|hl
  · exact ho i j hl
  have hh : A i j = A j i := by simpa using congrArg (fun Z => Z j i) ha.isHermitian.eq
  rw [hh,level_comm]
  exact ho j i hl

variable (h : ∀ i : Site, p.Suitable i)
variable {f : Chart} {l r : Wing ℤ}

theorem resolved (g : (p.bundle h).Ready) (hi : L.fits n a) (hj : R.fits n b)
    (hl : Test.each n (L.same R)) (hr : Test.each n (P.good L R))
    (hx : p.ReadLeg h k l.1 a L.path f (rows X)) (hy : p.ReadLeg h k r.1 b R.path f (rows Y))
    (hp : Panels X Y H P) :
    Nearby (p.contact h k f l r L R n) H :=
  hp.close hr (p.contact_pos h g) (p.raw_error h hi hj hl hx hy)

end Board

end XY.Square.Weld.Loom
