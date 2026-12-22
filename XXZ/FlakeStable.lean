module

public import XXZ.FlakeChoice

/-!
# Uniform scale-linear cost for fully tiled magnetization violations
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

variable {κ m e b δ : ℝ} {l : ℕ}

def StableBoxes (t K m e s : ℝ) (B : ℕ) :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ L : ℕ in atTop, ∀ β : ℝ, β₀ ≤ β →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n : ℕ) [NeZero n],
    Tempo β N n → ∀ p : Layout L N, Fits p n B → p.Tails t K (dt N*β) m e s

theorem Setup.tails (p : Setup t κ m e b δ R) (hk : Cusp.Band t κ δ K)
    (hx : 1 ≤ (K-2*t)*(side R l:ℝ)^2) :
    StableBoxes t K m e (b/2*side R l) (side R l) := by
  obtain ⟨C,γ,ε,q,hp,hc,hh⟩ := p.data
  have hu := rate_probe p.band q.factor.eps hh hx
  have hv := p.pos
  have hB : 0 < (side R l:ℝ) := by exact_mod_cast NeZero.pos _
  have hy : 0 < rate b (side R l) := by unfold rate; positivity
  refine ⟨2*(2+1+l+1)/rate b (side R l),by positivity,?_⟩
  filter_upwards [hp K hk] with L hL
  intro β ht
  by_cases hl : 2 ∣ L+3
  · have hb : 0 < β := lt_of_lt_of_le (by positivity) ht
    rw [div_le_iff₀ hy] at ht
    have he : 1 ≤ β*rate b (side R l) := by linarith [(Nat.cast_nonneg (α:=ℝ) l)]
    have hd : 1 ≤ β*(δ*(K-2*t)*ε) := he.trans (by gcongr)
    filter_upwards [hL hl β hb hd,hc.ladder (q.phase hk hb he) hl] with N hn hs
    intro _ n _ h p' hq
    exact hs.tails h hq (Detected.weaken hn q.base.pos hk.1 hb hu)
      q.base.low q.pos q.tol hv (by linarith)
  exact Eventually.of_forall fun _ _ _ _ _ p' _ =>
    (hl p'.parity).elim

end XY.Square.Sleet
