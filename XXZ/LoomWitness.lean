module

public import XXZ.LoomPrices

/-!
# Integer witnesses for all terms of a horizontal cylinder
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

def rate (n : ℤ) := ((2:ℝ)^550)⁻¹ * n

theorem proved_weight {l r : Wing ℤ} {X Y : Double} {Z : ℕ → Rows} {P : ℤ}
    (hx : Diag 243 338 X (p.WF h k l)) (hy : Diag 243 338 Y (p.WF h k r))
    (hz : Piece (p.testP k X Z) 0 89) (hp : p.sent 434 k 0 Z Y.signed = P) :
    massH (p.bundle h) p.display k l r 1 0 = rate P := by
  rw [p.horizontal_mass h hx hy hz,hp]; rfl

theorem proved_gain (L : Line) {l r : Wing ℤ} {X Y : Double} {Z : ℕ → Rows} {P : ℤ}
    (hn : n ≤ 89) (hx : Tagged 243 338 n L.toCol L.fromCol X (p.WF h k l))
    (hy : Tagged 243 338 n L.toCol L.fromCol Y (p.WF h k r))
    (hz : Piece (p.testA L n X Z) 0 n) (hp : moved n Z Y = P) :
    p.earns h L n k l r = rate P := by
  rw [p.shift_eq h L hn hx hy hz,hp]; rfl

theorem proved_mass {l r : Wing ℤ} {X Y : Double} {u : ℤ} {P : ℤ}
    (hx : Diag 243 338 X (p.WF h k l)) (hy : Diag 243 338 Y (p.WF h k r))
    (hp : p.sent 338 k u X.signed Y.plain = P) :
    massV (p.bundle h) p.display k l r u = ((2:ℝ)^486)⁻¹ * P := by
  rw [p.vertical_mass h hx hy u,hp]

end Board

def combined (m : ℤ) := ((2:ℝ)^166)⁻¹ * m

theorem combine_loss {p : Board} {u v : ℕ → ℤ} (t : p.Portion u v 0 89) {m : ℤ}
    (h : addUp 89 v = m) : (p.bundle t.accepted).m = combined m := by
  rw [t.total_m,h]
  rfl

theorem full (G : Fin 3 × Fin 3 → ℝ) :
    ∑ i, ∑ j, G (i,j) = G (0,0) + G (0,1) + G (0,2) +
      (G (1,0) + G (1,1) + G (1,2)) + (G (2,0) + G (2,1) + G (2,2)) := by
  simp [Fin.sum_univ_succ,add_assoc]


end XY.Square.Weld.Loom
