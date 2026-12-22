module

public import XXZ.RegionSize

/-!
# A compatible time period for every sufficiently low positive temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {n B T : ℕ} [NeZero B]

theorem time_period (hb : 8*B ≤ β) :
    ∃ T : ℕ, 0 < T ∧ 2*B ∣ T ∧ (T:ℝ) ≤ β ∧ β ≤ 2*T := by
  have hx : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hp : 0 < β := by linarith
  let k := ⌊β/(2*B)⌋₊
  have hl : (k:ℝ) ≤ β/(2*B) := Nat.floor_le (by positivity)
  have hu : β/(2*B) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity)] at hu
  refine ⟨2*B*k,?_,dvd_mul_right _ _,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < 2*B*k by nlinarith)
  · push_cast; nlinarith
  push_cast; nlinarith

omit [NeZero B] in
theorem fine_time (h : 2*B ∣ T) (hx : 2*B ∣ L+3) (hl : (T:ℝ) ≤ β) (hu : β ≤ 2*T)
    (n : ℕ) : Room L (T*n) n B ∧ Tempo β (T*n) n := by
  constructor
  · refine ⟨?_,hx⟩
    rw [mul_comm n B,← mul_assoc]
    exact mul_dvd_mul h dvd_rfl
  constructor
  · rw [Nat.cast_mul]
    gcongr
  rw [Nat.cast_mul,← mul_assoc]
  gcongr

end XY.Square.Region
