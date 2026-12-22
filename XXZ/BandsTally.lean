module

public import XXZ.BandsParcel

/-!
# A certificate for one tile from its 25 frequency polynomials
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

def tally (m I J : ℕ) (B : Pin → Rates) (c : Cubic) : Bill :=
  fun M r => (1/25:ℝ) * ∑ j, (B j).net (table m I J j) (c.charge (table m I J j)) M r

theorem tile_limit (m I J : ℕ) (B : Pin → Rates) (c : Cubic) :
    Under (fun n M r => (1/25:ℝ) * ∑ j, (B j).bill c M r (recap m I J j n))
      (tally m I J B c) := by
  have hh := Under.sum (S:=univ) (f:=fun j n M r => (B j).bill c M r (recap m I J j n))
    (q:=fun j => (B j).net (table m I J j) (c.charge (table m I J j)))
    (fun j _ => bill_limit m I J j (B j) c)
  exact hh.mul (by norm_num : (0:ℝ) ≤ 1/25)

theorem Admissible.parcel {B : Pin → Rates} {c : Cubic} (hb : Admissible P m I J B)
    (hc : c.covers m I J) (hi : I < m) (hj : J < m) (hp : 0 < max I J) :
    Parcel P m I J (tally m I J B c) := by
  intro ε hε
  filter_upwards [tile_limit m I J B c ε hε,eventually_gt_atTop 0] with n hu hn M r F he hr hg
  refine le_trans ?_ (hu M r he hr)
  let g (j : Pin) (x y : ℝ) :=
    weight j x y * (B j).bill c M r (notes (stretch m I x) (stretch m J y))
  have hs : block n I J F ≤ sample n (fun x y => ∑ j, g j x y) := by
    apply block_le_sample hi hj hn hg
    intro x hx y hy w hw
    refine (hb.price hx hy hw (no_peak (Nat.zero_lt_of_lt hi) hp hx hy)).trans ?_
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (weight_pos hx hy j)
    exact (B j).price_le c (hb.pos j) (by linarith only [hr.1]) (hc x hx y hy) M
  rw [sample_group g] at hs
  simp only [recap_sum,← mul_sum]
  unfold g at hs
  linarith only [hs]

end XY.Square.Bands
