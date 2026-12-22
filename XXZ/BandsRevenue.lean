module

public import XXZ.BandsInvoice

/-!
# Combining the twenty-five quadrature contributions on a single tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

abbrev Tokens := Pin → ℕ

def sumsAt (Z : Tokens) (k : ℕ) : ℤ := ∑ p, data (Z p) k

def totalsAt (n I J : ℕ) (Z : Tokens) : Chart := fun k i j =>
  ∑ p, data (Z p) k * avgInt n I p.1 i * avgInt n J p.2 j

def mirror (T : Chart) (k : ℕ) : Sheet := fun i j => T k i j + T k j i

theorem whole_eq (n I J : ℕ) (Z : Tokens) (k : ℕ) :
    whole (mirror (totalsAt n I J Z) k) =
      ∑ p, present (data (Z p)) k • squareTable n I J p := by
  ext z
  simp only [whole,mirror,totalsAt,Int.cast_add,Int.cast_sum,Int.cast_mul,← sum_add_distrib,
    sum_div,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,squareTable,weave,avgReal,present]
  refine sum_congr rfl fun p _ => ?_
  simp only [tableDen,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]
  have hp : (0:ℝ) < avgDen := by unfold avgDen qBase precision; positivity
  field_simp

theorem collect_ticket (n I J : ℕ) (Z : Tokens) (k : ℕ) (T : Ticket) :
    ∑ p, present (data (Z p)) k * T (squareTable n I J p) =
      T (whole (mirror (totalsAt n I J Z) k)) := by
  simp only [whole_eq,map_sum,map_smul,smul_eq_mul]

theorem margin_sum (Z : Tokens) (q : PolynomialPrice) :
    ∑ p, present (data (Z p)) 0 * q.real.margin = (sumsAt Z 0:ℝ)*q.real.margin := by
  simp only [sumsAt,present,Int.cast_sum,sum_mul]

theorem expend {z : ℕ} {k : ℕ} (hk : 0 < k) :
    |present (data z) k / unitPrice| ≤ 2^23 := by
  rw [abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  have he : |data z k| ≤ (2:ℤ)^87 := by
    have hh : digit 88 z k < 2^88 := Nat.mod_lt _ (by positivity)
    rw [data,scalar,ite_eq_right hk.ne',abs_le]
    omega
  unfold present
  have hh : |(data z k:ℝ)| ≤ 2^87 := by exact_mod_cast he
  exact hh.trans (by norm_num [unitPrice])

def rounding : ℝ := 1/2000000

theorem loss_bound (z : ℕ) : (amounts (data z)).loss ≤ rounding := by
  unfold Rates.loss rounding
  simp only [amounts]
  linarith only [expend (z:=z) (k:=1) (by decide),expend (z:=z) (k:=2) (by decide),
    expend (z:=z) (k:=3) (by decide)]

end XY.Square.Bands.Ledger
