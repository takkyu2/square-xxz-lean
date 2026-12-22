module

public import XXZ.LoomRead

/-!
# Two projected weights and a horizontal shift contribution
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

variable (h : ∀ i : Site, p.Suitable i)

def testP (k : ℕ) (X : Double) (Z : ℕ → Rows) (i : ℕ) :=
  p.flag i k != 0 || p.channel X.signed 338 k 1 i i == Z i

theorem horizontal_mass {l r : Wing ℤ} {X Y : Double} {Z : ℕ → Rows}
    (hx : Diag 243 338 X (p.WF h k l)) (hy : Diag 243 338 Y (p.WF h k r))
    (hz : Piece (p.testP k X Z) 0 89) :
    massH (p.bundle h) p.display k l r 1 0 =
      ((2:ℝ)^550)⁻¹ * p.sent 434 k 0 Z Y.signed := by
  rw [p.WF_eq] at hx hy
  rw [massH_proj]
  let A (i : Site) := dress (p.bundle h) (p.W h k l i i)
  have hp (i : Site) := p.channel_ok h X.signed (A:=A) (a:=338) (d:=243)
    (by decide) hx.turn k 1 i i
  refine p.sent_ok (A:=fun i => projectBit (p.bundle h) p.display k 1 A i i)
    (B:=fun i => dress (p.bundle h) (p.W h k r i i)) k 0 (d:=307) (a:=434)
    (by decide) ?_ (fun i _ => hy.turn i)
  intro i hi
  have he := hz i (Nat.zero_le _) i.isLt
  change p.flag i k = 0 at hi
  simp [testP,hi] at he
  rw [← he]
  exact hp i

variable (L : Line)

def testA (n : ℕ) (X : Double) (Z : ℕ → Rows) (j : ℕ) :=
  p.weave L.toCol L.fromCol X.signed n 338 (L.fromCol j) (L.toCol j) == Z j

def moved (n : ℕ) (Z : ℕ → Rows) (Y : Double) :=
  addUp n fun j => inner 434 (Z j) (Y.signed j)

def earns (h : ∀ i : Site, p.Suitable i) (L : Line) (n k : ℕ) (l r : Wing ℤ) :=
  movement (p.bundle h) (b:=p.display) (k:=k)
    (fun i : Fin n => L.fromCol i) (fun i => L.toCol i) l r

theorem shift_eq {l r : Wing ℤ} {X Y : Double} {Z : ℕ → Rows}
    (hn : n ≤ 89)
    (hx : Tagged 243 338 n L.toCol L.fromCol X (p.WF h k l))
    (hy : Tagged 243 338 n L.toCol L.fromCol Y (p.WF h k r))
    (hz : Piece (p.testA L n X Z) 0 n) :
    p.earns h L n k l r = ((2:ℝ)^550)⁻¹ * moved n Z Y := by
  rw [p.WF_eq] at hx hy
  rw [earns,movement_proj,moved,addUp_eq,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h₁ (i : Fin n) : sized (X.signed i) := fun _ => (hx.signed i).1
  have hp := p.weave_ok h L.toCol L.fromCol X.signed (d:=243) (a:=338)
    (by decide) hn h₁ (L.fromCol j) (L.toCol j)
  have he := eq_of_beq (hz j (Nat.zero_le _) j.isLt)
  rw [he] at hp
  refine inner_ok (a:=434) (d:=307) (by decide) ?_ (hy.signed j)
  refine ⟨hp.1,Eq.trans ?_ hp.2⟩
  refine sum_congr rfl fun i _ => ?_
  rw [as_eq (hx.signed i).1,← (hx.signed i).2]
  rfl

end Board

end XY.Square.Weld.Loom
