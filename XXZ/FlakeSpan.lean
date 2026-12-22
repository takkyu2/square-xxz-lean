module

public import XXZ.FlakeEdge

/-!
# Both ends of the scale sequence control the signal
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

variable {k l : ℕ}

theorem decay_reverse (h : k ≤ l) (R : ℕ) :
    (side R k:ℝ) ≤ decay (l-k)*side R l := by
  have hs : side R l = 2^(l-k)*side R k := by
    unfold side
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  rw [hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,decay,← mul_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem tol_large (he : 0 < ε) (h : k ≤ l) (R : ℕ) :
    ε*side R k ≤ tol ε l k * side R l := by
  refine (mul_le_mul_of_nonneg_left (decay_reverse h R) he.le).trans ?_
  rw [tol,mul_assoc]
  gcongr
  exact le_add_of_nonneg_left (decay_pos k).le

theorem tol_small (he : 0 < ε) (k l R : ℕ) :
    ε^2*(R+3:ℕ) ≤ (tol ε l k)^2*side R k := by
  have ht : ε*decay k ≤ tol ε l k :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (decay_pos _).le) he.le
  have := decay_pos k
  calc
    _ ≤ ε^2*(R+3:ℕ)*(decay k^2*(2:ℝ)^k) :=
      le_mul_of_one_le_right (by positivity) (decay_growth k)
    _ = (ε*decay k)^2*side R k := by rw [side,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
    _ ≤ _ := by gcongr

end XY.Square.Sleet
