module

public import XXZ.CutWitness

/-!
# A uniform exponential bound on the entropy of unaligned path witnesses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

def bits (j : ℕ) := 9*bills j + 4*2^j

theorem power_le (j : ℕ) : power j ≤ 256*pace j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih _ =>
    rw [power,power,pace_next]
    have := pace_le j
    omega

theorem price (j : ℕ) : (power (j+1)+2)*2*2 + bits j + bits j ≤ bits (j+1) := by
  have := power_le (j+1)
  have := pace_le j
  have := pace_pos j
  rw [bits,bits,bills,pow_succ]
  omega

theorem options_size (j : ℕ) (o : Point) : (options j o).card ≤ 2^((power (j+1)+2)*2*2) := by
  have hl : 2*len (j+1)+1 ≤ 2^(power (j+1)+2) := by
    have : 0 < 2^power (j+1) := by positivity
    rw [len,heights,pow_add]
    omega
  have hh := (size o (len (j+1))).trans (Nat.pow_le_pow_left hl 2)
  apply (card_filter_le ..).trans
  rw [card_product,pow_mul,pow_mul,sq (_^2)]
  exact Nat.mul_le_mul hh hh

theorem cert_count (j : ℕ) (o : Point) : (cert j o).card ≤ 2^bits j := by
  induction j generalizing o with
  | zero =>
    rw [cert]
    exact card_image_le.trans ((size ..).trans (by decide))
  | succ j ih =>
    rw [cert]
    apply card_biUnion_le.trans
    apply le_trans (b:=∑ _p ∈ options j o, 2^bits j * 2^bits j)
    · apply sum_le_sum
      intro p _
      apply card_image_le.trans
      rw [card_product]
      exact Nat.mul_le_mul (ih _) (ih _)
    rw [sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (options_size j o)).trans
    rw [← mul_assoc,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (price j)

theorem total_count (j : ℕ) : (len j+1) * 2^bits j ≤ 2^(5000*2^j) := by
  have hi : pace j ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) (by omega : j/2 ≤ j)
  have hb : power j + 1 + bits j ≤ 5000*2^j := by
    have := power_le j
    have := bills_le j
    have := binary j
    unfold bits
    omega
  have hu : len j+1 ≤ 2^(power j+1) := by
    rw [len,heights,pow_succ]
    have : 0 < 2^power j := by positivity
    omega
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hb

end XY.Square.Cut
