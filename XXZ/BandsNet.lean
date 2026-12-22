module

public import XXZ.BandsRevenue

/-!
# A single integer upper rounding of the complete inverse term
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def oddTerms (T : Chart) (M : Moments) :=
  oddRow M 1 (whole (mirror T 1)) + oddRow M 3 (whole (mirror T 2)) +
    oddRow M 5 (whole (mirror T 3))

def portfolio (T : Chart) (c : ℤ) : Bill :=
  fun M r => (oddTerms T M + (c:ℝ)/tableDen * r)/(25*unitPrice) + rounding

def marginPrice (q : PolynomialPrice) (n I J : ℕ) (p : Pin) :=
  q.real.charge (squareTable n I J p) + q.real.margin

def chargeAt (n I J : ℕ) (Z : Tokens) :=
  costUp (invoice n I J) (mirror (totalsAt n I J Z) 0) (sumsAt Z 0)

theorem net_terms (q : PolynomialPrice) (Z : Tokens) (n I J : ℕ) (M : Moments) (r : ℝ) :
    (∑ p, (amounts (data (Z p))).net (squareTable n I J p) (marginPrice q n I J p) M r) =
      (oddTerms (totalsAt n I J Z) M +
        (q.real.charge (whole (mirror (totalsAt n I J Z) 0)) +
        (sumsAt Z 0:ℝ)*q.real.margin) * r)/unitPrice := by
  simp only [Rates.net,amounts,oddTerms,marginPrice,div_mul_eq_mul_div,mul_add,
    sum_add_distrib,← sum_div,← sum_mul,collect_ticket,add_div,add_mul]
  simp only [sumsAt,present,Int.cast_sum]

theorem rem_bound (Z : Tokens) :
    (∑ p, (amounts (data (Z p))).loss) ≤ 25 * rounding := by
  have hh := sum_le_sum (s:=univ) fun p _ => loss_bound (Z p)
  simpa [Pin,Tap] using hh

theorem portfolio_bound {Z : Tokens} {q : PolynomialPrice} (hq : 0 < q.den)
    (n I J : ℕ) (M : Moments) {r : ℝ} (hr : 0 ≤ r) :
    settled n I J (fun p => amounts (data (Z p))) (marginPrice q n I J) M r ≤
      portfolio (totalsAt n I J Z) (costUp q (mirror (totalsAt n I J Z) 0) (sumsAt Z 0)) M r := by
  rw [settled,sum_add_distrib,net_terms]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (price_bound hq _ _) hr)) unit_pos.le) (rem_bound Z)) (by norm_num : (0:ℝ) ≤ 1/25)).trans ?_
  rw [portfolio]
  apply le_of_eq
  ring

theorem parcel_bound {Z : Tokens} {P : Program}
    (hi : Within n I) (hj : Within n J) (hp : 0 < max I J)
    (hb : Admissible P (2^n) I J (fun p => amounts (data (Z p))))
    (hl : 0 < bottom n I J) (ht : 0 < topGap n I J) :
    Parcel P (2^n) I J (portfolio (totalsAt n I J Z) (chargeAt n I J Z)) := by
  have he := envelope_covers hi hj hl
  rw [← invoice_eq hl ht] at he
  apply (settle hi hj hp hb he (D:=marginPrice (invoice n I J) n I J) (fun _ => le_rfl)).weaken
  intro M r _ hr
  exact portfolio_bound (invoice_pos hl ht) n I J M (by linarith only [hr.1])

end XY.Square.Bands.Ledger
