module

public import XXZ.StripRotate

/-!
# Two additional variational lines for the plane by interchanging axes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Neel

open CellOrder Finset Matrix Pulse.Axis

variable {L : ℕ} {t K a b : ℝ} {ω : State} {x y : Cell}

theorem turned_high (ht : 0 < t) (hk : 0 ≤ K) :
    (2*t+K)*(144253215/10^9) + 4*t*(187703159/10^9) ≤
      pressure t K (2*K) - K/2 := by
  have h : 0 < 2*t+K := by positivity
  have q := SquareBand.Input.High.line (by positivity : 0 ≤ (2*t+K)/4)
    (by positivity : 0 ≤ 2*t)
  linarith only [q,pressure_turn h]

theorem turned_plane (ht : 0 < t) (hk : 0 ≤ K) :
    (2*t+K)*(177774342/10^9) + 4*t*(156614924/10^9) ≤
      pressure t K (2*K) - K/2 := by
  have h : 0 < 2*t+K := by positivity
  have q := SquareBand.Input.Plane.line (by positivity : 0 ≤ (2*t+K)/4)
    (by positivity : 0 ≤ 2*t)
  linarith only [q,pressure_turn h]

theorem turned_lines (hk : 0 ≤ K) :
    2 * max (0.2598297665 + 0.0721266075*K) (0.245502095 + 0.088887171*K) ≤
      pressure (1/2) K (2*K) - K/2 := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  rcases le_total (0.2598297665 + 0.0721266075*K) (0.245502095 + 0.088887171*K) with e|e
  · rw [max_eq_right e]
    linarith only [turned_plane ht hk]
  rw [max_eq_left e]
  linarith only [turned_high ht hk]

end XY.Square.Neel
