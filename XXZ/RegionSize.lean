module

public import XXZ.RegionLaplace

/-!
# Time layers and number of blocks at bounded aspect ratio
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

variable {n B : ℕ} [NeZero n] [NeZero B]

omit [NeZero N] in
theorem slices (hp : Fits p n B) (ht : Tempo β N n) :
    β*(1/(2*B)) ≤ p.t.count := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have he : (N:ℝ) = p.t.count*((n:ℝ)*B) := by exact_mod_cast p.t.size.trans (by rw [hp.time])
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hn
  linear_combination ht.high + 2*he

omit [NeZero N] in
theorem many (hp : Fits p n B) (ht : Tempo β N n) (hb : 8*B ≤ β) :
    4 ≤ p.t.count := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hh := slices hp ht
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
  exact_mod_cast (show (4:ℝ) ≤ p.t.count by nlinarith)

theorem size_cost (hp : Fits p n B) (ht : Tempo β N n) :
    (Fintype.card p.Blocks:ℝ) ≤ β*volume L := by
  have hu := ht.count hp.place
  have hB : (1:ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne B)
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)).trans hu

end XY.Square.Region
