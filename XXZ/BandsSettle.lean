module

public import XXZ.BandsLoss
public import XXZ.BandsMargin
public import XXZ.BandsEndpoints

/-!
# Sufficient rational tests for every rectangular tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def settled (n I J : ℕ) (B : Pin → Rates) (D : Pin → ℝ) : Bill :=
  fun M r => 1/25 * ∑ p, ((B p).net (squareTable n I J p) (D p) M r + (B p).loss)

theorem settle {B : Pin → Rates} {c : Cubic} {D : Pin → ℝ}
    (hi : Within n I) (hj : Within n J) (hp : 0 < max I J)
    (hb : Admissible P (2^n) I J B) (hc : c.covers (2^n) I J)
    (hd : ∀ p, c.charge (squareTable n I J p) + c.margin ≤ D p) :
    Parcel P (2^n) I J (settled n I J B D) := by
  apply (hb.parcel hc hi.2.2.1 hj.2.2.1 hp).weaken
  intro M r hm hr
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by norm_num : (0:ℝ) ≤ 1/25)
  have he : Close (table (2^n) I J p) (squareTable n I J p) := fun _ hz => table_approx hi hj p hz
  exact Rates.safe he hm (B p) (hb.pos p) (by linarith only [hr.1]) ((c.safe he).trans (hd p))

end XY.Square.Bands
