module

public import XXZ.DawnHere

/-!
# A single pair of thresholds for a finite tower
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {m e : ℝ} {B : ℕ} [NeZero B]

theorem Ready.handles (h : Ready t K m e a c B) (ht : 0 < t) (hk : 2*t < K)
    (hc : 0 < c) (j : ℕ) : Handles t K m e a B j := by
  induction j with
  | zero =>
    obtain ⟨b,hb,hh⟩ := h.2.2 0
    refine ⟨b,hb,?_⟩
    filter_upwards [hh] with L hl
    intro β hβ
    filter_upwards [hl β hβ] with N hn
    intro _ n _ hq k h₀
    obtain rfl := Nat.eq_zero_of_le_zero h₀
    exact h.here ht hk hc (hb.trans_le hβ) (k:=0) (hn _ hq)
  | succ j ih =>
    obtain ⟨b,hb,hh⟩ := h.2.2 (j+1)
    obtain ⟨d,hd,hu⟩ := ih
    refine ⟨max b d,hb.trans_le (le_max_left ..),?_⟩
    filter_upwards [hh,hu] with L hl hv
    intro β hβ
    obtain ⟨hp,hf⟩ := max_le_iff.mp hβ
    filter_upwards [hl β hp,hv β hf] with N h₁ h₂
    intro _ n _ hq k h₀
    rcases Nat.eq_or_lt_of_le h₀ with rfl|hk'
    · exact h.here ht hk hc (hb.trans_le hp) (k:=j+1) (h₁ _ hq)
    exact h₂ _ hq k (Nat.le_of_lt_succ hk')

end XY.Square.Dawn
