module

public import XXZ.BandsWithin
public import XXZ.BandsDyadic

/-!
# Rational tensor tables and their simultaneous rounding errors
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

def squarePanel (n I J : ℕ) (p : Pin) := weave (ctrlReal n I p.1) (ctrlReal n J p.2)
def squareTable (n I J : ℕ) (p : Pin) := weave (avgReal n I p.1) (avgReal n J p.2)

def Boxed (D : ℕ) (z : Cell) := z.1.natAbs ≤ D ∧ z.2.natAbs ≤ D

theorem panel_approx (hi : Within n I) (hj : Within n J) (p : Pin)
    {z : Cell} (hz : Boxed 25 z) :
    |panelCoeff (2^n) I J p z - squarePanel n I J p z| ≤ 1/2^68 := by
  apply le_trans _ (show 2*16*(16/10^27:ℝ)+(16/10^27)^2 ≤ 1/2^68 by norm_num)
  exact average_approx
    (product_approx (control_bound ..) (control_bound ..) (hi.control _ hz.1) (hj.control _ hz.2))
    (product_approx (control_bound ..) (control_bound ..) (hi.control _ hz.2) (hj.control _ hz.1))

theorem table_approx (hi : Within n I) (hj : Within n J) (p : Pin)
    {z : Cell} (hz : Boxed 5 z) :
    |table (2^n) I J p z - squareTable n I J p z| ≤ 5/10^21 := by
  apply le_trans _ (show 2*1*(2/10^21:ℝ)+(2/10^21)^2 ≤ 5/10^21 by norm_num)
  exact average_approx
    (product_approx (line_bound ..) (line_bound ..) (hi.integral _ hz.1) (hj.integral _ hz.2))
    (product_approx (line_bound ..) (line_bound ..) (hi.integral _ hz.2) (hj.integral _ hz.1))

def Restricted (T : Ticket) (D : ℕ) (g : Harmonics) (b : ℝ) :=
  ∀ h : Harmonics, (∀ z, Boxed D z → |h z| ≤ g z) → |T h| ≤ b

theorem rounded_filters (hi : Within n I) (hj : Within n J) {A : Pin → Values} {E : Values}
    (he : ∀ k, Restricted (P k) 25 (fun z => allowance (2^n) z+1/2^68) (E k))
    (ha : ∀ p k, P k (squarePanel n I J p) + E k ≤ A p k) :
    Above P (2^n) I J A := by
  intro x hx y hy k
  let F := ∑ p, weight p x y • squarePanel n I J p
  have hf (z : Cell) (hz : Boxed 25 z) :
      |mixTable (2^n) I J x y z - F z| ≤ 1/2^68 := by
    simp only [mixTable,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib,← mul_sub]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ p, weight p x y * (1/2^68) := sum_le_sum fun p _ => by
        rw [abs_mul,abs_of_nonneg (weight_pos hx hy p)]
        exact mul_le_mul_of_nonneg_left (panel_approx hi hj p hz) (weight_pos hx hy p)
      _ = _ := by rw [← sum_mul,weight_total,one_mul]
  let H := notes (stretch (2^n) I x) (stretch (2^n) J y)
  have ht := he k (H-F) fun z hz => (abs_sub_le _ (mixTable (2^n) I J x y z) _).trans
    (add_le_add (mixTable_error (2^n) I J hx hy z) (hf z hz))
  rw [map_sub] at ht
  simp only [F,map_sum,map_smul,smul_eq_mul] at ht
  have hv := sum_le_sum (s:=univ) fun p _ => mul_le_mul_of_nonneg_left (ha p k) (weight_pos hx hy p)
  simp only [mul_add,sum_add_distrib,← sum_mul,weight_total,one_mul] at hv
  change P k H ≤ _
  linarith only [le_abs_self _ |>.trans ht,hv]

end XY.Square.Bands
