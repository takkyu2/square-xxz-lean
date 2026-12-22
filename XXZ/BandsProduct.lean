module

public import XXZ.BandsScript

/-!
# Bilinear form of the rounded panel constraints
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def columnVal (C : Chart) (X : Data) (k j : ℕ) :=
  ∑ i ∈ range 26, (C k i j + C k j i)*X i

def product (C : Chart) (X Y : Data) (k : ℕ) :=
  ∑ j ∈ range 26, columnVal C X k j * Y j

def panelDen := 2*ctrlDen^2
theorem ctrl_pos : (0:ℝ) < ctrlDen := by unfold ctrlDen precision; positivity
theorem panel_pos : (0:ℝ) < panelDen := by unfold panelDen ctrlDen precision; positivity

theorem product_eq (C : Chart) (X Y : Data) (k : ℕ) :
    product C X Y k = ∑ i ∈ range 26, ∑ j ∈ range 26,
      C k i j * (X i * Y j + X j * Y i) := by
  simp only [product,columnVal,sum_mul,add_mul,mul_add,sum_add_distrib,mul_assoc]
  rw [sum_comm (s:=range 26) (t:=range 26) (f:=fun j i => C k i j*(X i*Y j))]

theorem script_eval (C : Chart) (s : Slot) (n I J : ℕ) (p : Pin) :
    program C s (squarePanel n I J p) =
      (product C (ctrlInt n I p.1) (ctrlInt n J p.2) s:ℝ) / panelDen / unitPrice := by
  change (∑ i ∈ range 26, ∑ j ∈ range 26, (C s i j:ℝ) * squarePanel n I J p (i,j)) / _ = _
  congr 1
  rw [product_eq]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,squarePanel,weave,ctrlReal,Int.natAbs_natCast,
    sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold panelDen
  have := ctrl_pos
  push_cast
  field_simp

def Funded (C : Chart) (n : ℕ) (E : ℕ → ℕ) :=
  ∀ k < 7, burden C n k ≤ E k*errDen n

def Respects (C : Chart) (n I J : ℕ) (E : ℕ → ℕ) (z t : ℕ) :=
  ∀ p : Pin, ∀ k < 7,
    product C (ctrlInt n I p.1) (ctrlInt n J p.2) k ≤
      (data (Factor.packet z (25*t+pinIndex p)) (4+k) - E k) * panelDen

theorem table_screen {C : Chart} {E : ℕ → ℕ} {z t : ℕ}
    (hi : Within n I) (hj : Within n J) (he : Funded C n E)
    (hh : Respects C n I J E z t) :
    Above (program C) (2^n) I J (slotValues z t) := by
  refine rounded_filters (E:=fun s => (E s:ℝ) / unitPrice) hi hj
    (fun s => bound_test (he s s.isLt)) ?_
  intro p s
  rw [script_eval,← add_div]
  apply div_le_div_of_nonneg_right _ unit_pos.le
  rw [← le_sub_iff_add_le,(div_le_iff₀ panel_pos)]
  unfold present
  exact_mod_cast hh p s s.isLt

end XY.Square.Bands.Ledger
