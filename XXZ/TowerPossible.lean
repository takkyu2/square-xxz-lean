module

public import XXZ.TowerScales

/-!
# Finite site response forced by a condensate window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
open Pin Pulse.Iso
variable {p : Parameters}

theorem possible (hp : Zone p.1 p.2.1) (hg : Ground p.1 p.2.1 p.2.2 L ψ) (hv : 0 ≤ ψ)
    (hn : R ≤ L) (hs : 0 < s) (hc : 0 < c) (ha : c*a < 2)
    (h₁ : (1 + 4/(2-c*a))^2 ≤ (c^2*r)^n) (hr : 0 ≤ r)
    (h₂ : r + n*(2 / volume R) ≤ mass (wide L R false *ᵥ ψ))
    (h₃ : c * (48*magnitude p.1 p.2.1 p.2.2*budget c n ^ 2 / volume R / s) ≤ 1) :
    a < rate (gen p L) (W 0) s := by
  by_contra! hb
  let u := geom (wide L R false) c n *ᵥ ψ
  have hj : Function.Injective (windowMap L R) := (embed hn).injective
  have hx := h₁.trans (scaled_growth (wide_pos L R) (normal hj) hc.le hr hv hg.1 h₂)
  have hy := gain (wide_pos L R) hc.le hv hg.1 n
  have hz := avg_bound hp hs hg hb R u
  have hl := total hg.toField hj (by norm_num) c n
  exact contradiction_bound hc ha hx hy hz
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hs.le) hc.le).trans h₃)

end XY.Square.Tower
