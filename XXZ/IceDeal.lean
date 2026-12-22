module

public import XXZ.IceCost

/-!
# Uniform estimate for label failures at independent spatial and temporal periods
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {κ m e b δ : ℝ} {l q : ℕ} [NeZero q]

def Calm (t K m e s : ℝ) (B : ℕ) [NeZero B] :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ L : ℕ in atTop, ∀ β : ℝ, β₀ ≤ β →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n : ℕ) [NeZero n],
    Tempo β N n → ∀ p : Layout L N, Fits p n B →
    Rare (Crown.weight t K (dt N * β)) (Crown.moment t K 0 β L)
      (s*B) (trouble n B m e p)

theorem calm (ht : 0 < t) (p : Setup t κ m e b δ R) (hk : Cusp.Band t κ δ K)
    (hx : 1 ≤ (K-2*t)*(side R l:ℝ)^2) (hp : Precision m e)
    (hm : 1/(q:ℝ)+2*e < m) (he : q ∣ side R l)
    (hs : 128*(tests q+2) ≤ b/2*side R l) :
    Calm t K m e (b/2/(64*tests q)) (side R l) := by
  obtain ⟨β₀,hb,hL⟩ := p.tails hk hx
  obtain ⟨r,hr⟩ := he
  refine ⟨β₀,hb,?_⟩
  filter_upwards [hL] with L hl
  intro β hβ
  filter_upwards [hl β hβ] with N hn
  intro _ n _ hg p' hq
  have := all_clear ht hk.1 (dtpos (hb.trans_le hβ) N) hs hp (hn n hg p' hq) hq hr hm
  rw [time_total,mul_div_right_comm] at this
  exact this

end XY.Square.Ice
