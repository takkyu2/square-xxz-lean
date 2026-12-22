module

public import XXZ.LoomTable

/-!
# Internal bond estimates from exact scalar subtotals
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

variable (l : Line)

def costV (n : ℕ) := addUp n fun i => closeV (l.normal i) (l.signed i)

def costH (n i : ℕ) := addUp n fun j =>
  bridge (l.signed i) (l.signed j)
    (p.jump (l.fromCol i) (l.toCol j)) (p.jump (l.fromCol j) (l.toCol i))

variable (h : ∀ j : Site, p.Suitable j)

theorem payV {q : ℤ} {r : ℝ} (hk : k < 8) (hc : p.checkLine l n)
    (hm : p.isV l n k) (hq : costV l n = q)
    (hr : r ≤ 2 * (((2:ℝ)^230)⁻¹ * q)) :
    (p.bundle h).Bond (n:=2) p.display (Bundle.bulkV k) r := by
  obtain ⟨hf,hg,hu⟩ := p.check_ok l hc
  apply vertical _ hf hg (p.isV_ok l hk hm)
  apply hr.trans_eq
  rw [← hq,costV,addUp_eq,Int.cast_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [p.valueV h (hu i),p.midV_eq h]

theorem payH {r : ℝ} (hk : k < 9) (hc : p.checkLine l n)
    (hm : p.isH l n k) (q : ℕ → ℤ) (hq : ∀ i : Fin n, p.costH l n i = q i)
    (hr : r ≤ 2 * (((2:ℝ)^294)⁻¹ * addUp n q)) :
    (p.bundle h).Bond (n:=3) p.display (Bundle.bulkH k) r := by
  obtain ⟨hf,hg,hu⟩ := p.check_ok l hc
  apply horizontal _ hf hg (p.isH_ok l hk hm)
  apply hr.trans_eq
  rw [addUp_eq,Int.cast_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← hq i,costH,addUp_eq,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [p.valueH h (hu i) (hu j),p.midH_eq h]

end Board

end XY.Square.Weld.Loom
