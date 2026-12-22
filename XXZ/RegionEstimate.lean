module

public import XXZ.RegionCert

/-!
# A volume-independent plateau criterion in terms of exceptional blocks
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

variable {B : ℕ} [NeZero B] {b : ℝ}

/-- A single size cutoff, independent of temperature, and a single
temperature cutoff, independent of the size of the torus. -/
theorem pressure (ht : 0 < t) (hk : 2*t < K) (he : Even B)
    (h : ∀ᶠ L : ℕ in atTop, 2*B ∣ L+3 → ∀ β : ℝ, b ≤ β → 0 < β → Regular t K β L B) :
    ∃ M : ℕ, Estimate t K (1/(B:ℝ)^3) (1/(2*B)) 2 B M (max b (8*B)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  refine ⟨M,Crown.estimate (NeZero.pos B) (by positivity) (by positivity) (by norm_num) ?_⟩
  intro L hl hx β hb hp y hy
  rw [mul_comm _ (Crown.moment ..)]
  exact (hM L hl hx β (le_trans (le_max_left _ _) hb) hp).exact_moment
    ht hk hp he (le_trans (le_max_right _ _) hb) hx hy

end XY.Square.Region
