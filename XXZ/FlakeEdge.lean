module

public import XXZ.FlakeWarn

/-!
# Box sides and tolerances decaying from the two ends of a dyadic chain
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

def side (R k : ℕ) := 2^k*(R+3)
instance side_ne (R k : ℕ) : NeZero (side R k) := ⟨by unfold side; positivity⟩

theorem side_succ (R k : ℕ) : side R (k+1) = 2*side R k := by
  unfold side
  rw [pow_succ',mul_assoc]

theorem side_dvd (h : k ≤ l) (R : ℕ) : side R k ∣ side R l :=
  mul_dvd_mul (pow_dvd_pow 2 h) dvd_rfl

def decay (i : ℕ) := (3/4:ℝ)^i
def tol (ε : ℝ) (l k : ℕ) := ε*(decay k + decay (l-k))

theorem decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity

theorem decay_cap (i : ℕ) : decay i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem tol_pos (he : 0 < ε) (k l : ℕ) : 0 < tol ε l k :=
  mul_pos he (add_pos (decay_pos _) (decay_pos _))

theorem tol_cap (he : 0 < ε) (k l : ℕ) : tol ε l k ≤ 2*ε := by
  rw [tol,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ he.le
  linarith [decay_cap k,decay_cap (l-k)]

theorem decay_growth (k : ℕ) : 1 ≤ decay k^2 * (2:ℝ)^k := by
  rw [decay,← pow_mul,mul_comm k,pow_mul,← mul_pow]
  exact one_le_pow₀ (by norm_num)

end XY.Square.Sleet
