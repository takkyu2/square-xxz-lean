module

public import XXZ.BandsClosing

/-!
# Kernel checks of the zero-momentum normalization and uniform bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def reachTest (C : Chart) :=
  (List.range 7).all fun k =>
    Nat.ble (countNat 26 fun i => countNat 26 fun j => (C k i j).natAbs) (10*unitPrice)

def origin (C : Chart) := isum 26 (fun i => isum 26 (fun j => C 0 i j))

theorem reachable_of_test {C : Chart} (h : reachTest C) : Reachable C := by
  intro x y k
  simp only [reachTest,List.all_eq_true,countNat_eq,List.mem_range,Nat.ble_eq] at h
  have hv := h _ k.isLt
  change (∑ i ∈ range 26, ∑ j ∈ range 26, (C k i j:ℝ)*basis (i,j) x y) / unitPrice ≤ _
  rw [div_le_iff₀ unit_pos]
  have hb : ∑ i ∈ range 26, ∑ j ∈ range 26, |(C k i j:ℝ)| ≤ 10 * (unitPrice:ℝ) := by
    exact_mod_cast (show (∑ i ∈ range 26, ∑ j ∈ range 26, |C k i j|) ≤ 10*(unitPrice:ℤ) by
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs] using
        Int.ofNat_le.mpr hv)
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hb
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (basis_bound ..)

theorem strength_eq (C : Chart) : strength (program C) = (origin C:ℝ) / unitPrice := by
  change (∑ i ∈ range 26, ∑ j ∈ range 26, (C 0 i j:ℝ)*basis (i,j) 0 0) / unitPrice = _
  simp [origin,isum_eq,basis,harm]

theorem strength_pos {C : Chart} (h : 0 < origin C) : 0 < strength (program C) := by
  rw [strength_eq]
  exact div_pos (by exact_mod_cast h) unit_pos

end XY.Square.Bands.Ledger
