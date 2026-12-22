module

public import XXZ.TraceCells

/-!
# A uniform signed error bound for all odd-moment coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum
open Ledger Factor

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {M : Moments}

def squareFee : ℝ := 25 * (Bank:ℝ)^2

theorem fee_pos : 0 < squareFee := by unfold squareFee Bank; positivity

theorem fee_eq : (common:ℝ) = squareFee * tableDen := by
  simp only [common,squareFee,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]
  ring

theorem price_close (T : Chart) (s : ℕ) (z : Cell) :
    |(price T s z:ℝ) + whole (Ledger.mirror T s) z / squareFee| ≤ 1 := by
  let x := Ledger.mirror T s z.1.natAbs z.2.natAbs
  have ha := Int.emod_nonneg (-x) common_pos.ne'
  have hb := Int.emod_lt_of_pos (-x) common_pos
  have he : -x % common + common * price T s z = -x := Int.emod_add_mul_ediv _ _
  have hu : (0:ℝ) < common := by exact_mod_cast common_pos
  have he' : ((-x % common:ℤ):ℝ) + (common:ℝ) * price T s z = -(x:ℝ) := by exact_mod_cast he
  have ha' : (0:ℝ) ≤ ((-x % common:ℤ):ℝ) := by exact_mod_cast ha
  have hb' : ((-x % common:ℤ):ℝ) < common := by exact_mod_cast hb
  change |(price T s z:ℝ) + (x:ℝ) / tableDen / squareFee| ≤ 1
  rw [div_div,show (tableDen:ℝ) * squareFee = common by rw [fee_eq,mul_comm]]
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [he',ha',hb',hu]

theorem odd_control (T : Chart) (s n : ℕ) (h : ∀ z, |M n z| ≤ 100000)
    (hn : (cells n).length ≤ 100) :
    oddSum T M s n + oddRow M n (whole (Ledger.mirror T s)) / squareFee ≤ 10000000 := by
  have hd : (disc n).card ≤ 100 := by
    rw [← cell_mem,List.toFinset_card_of_nodup (cell_ok n)]
    exact hn
  unfold oddSum
  change _ + (∑ z ∈ disc n, whole _ z * M n z) / _ ≤ _
  rw [sum_div,← sum_add_distrib]
  refine le_trans (b:=∑ _z ∈ disc n, (100000:ℝ)) (sum_le_sum fun z _ => ?_) ?_
  · rw [show whole (Ledger.mirror T s) z * M n z / squareFee =
      whole (Ledger.mirror T s) z / squareFee * M n z by ring,← add_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (price_close ..) (h z) (abs_nonneg _) zero_le_one).trans (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  have he : ((disc n).card:ℝ) ≤ 100 := by exact_mod_cast hd
  linarith only [he]

def oddPart (T : Chart) (M : Moments) := oddSum T M 1 1 + oddSum T M 2 3 + oddSum T M 3 5

theorem difference (T : Chart) (h : Eligible M) :
    oddPart T M + oddTerms T M / squareFee ≤ 30000000 := by
  have h1 (z) : |M 1 z| ≤ 100000 := (h z 0 1).trans (by norm_num [cost])
  have h3 (z) : |M 3 z| ≤ 100000 := (h z 1 2).trans (by norm_num [cost,Nat.factorial])
  have h5 (z) : |M 5 z| ≤ 100000 := (h z 2 3).trans (by norm_num [cost,Nat.factorial])
  rw [oddPart,oddTerms,add_div,add_div]
  linarith only [odd_control T 1 1 h1 (by decide +kernel),odd_control T 2 3 h3 (by decide +kernel),
    odd_control T 3 5 h5 (by decide +kernel)]

end XY.Square.Bands.Spins
