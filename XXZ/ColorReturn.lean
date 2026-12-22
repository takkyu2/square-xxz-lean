module

public import XXZ.ColorCount

/-!
# Cancelling all coefficients beyond the shared spin dictionary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

open Spins

variable {b : Sector} {j k i : ℕ} {l v : Terms}

open Cohort

variable {D E : Index} {a a' : Report} {p q r : List Row} {u v : Row} {i j m n : ℕ}

def noRemainder (r : ℕ → ℤ) (k : ℕ) := r k == 0

theorem Nonnegative.restrict {r : ℕ → ℤ} (h : Nonnegative (augment D E n) m r)
    (hr : Verified (noRemainder r) (2*n) (512*m - 2*n)) : Nonnegative D m r := by
  filter_upwards [h] with w hw
  refine hw.trans_eq ?_
  rw [suma,suma]
  apply total_eq
  intro z hz
  obtain ⟨k,hk,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  rw [List.mem_range] at hk hj
  by_cases he : 512*k+j < 2*n
  · have hi : idOf (slot (512*k+j)) < n := by
      have hi : idOf (slot (512*k+j)) ≤ (512*k+j)/2 := by
        change (((512*k+j) >>> 1 + ((_) <<< 20)) &&& (2^20-1)) ≤ _
        rw [Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_right,
          Nat.shiftRight_eq_div_pow]
        exact Nat.mod_le _ _
      omega
    simp only [mon,Prism.face,Prism.augment,Nat.blt_eq.mpr hi,Bool.cond_true]
  have hz : r (512*k+j) = 0 := beq_iff_eq.mp (hr _ (by omega) (by omega))
  simp only [hz,Int.cast_zero,zero_mul]

end XY.Square.Dots.SpinForm
