module

public import XXZ.MastLog

/-!
# The full geometric budget eventually holds uniformly in each shell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

theorem eventual (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ d, Shell d k → Large b c C d (2^k) ((2^k)^4) (2*k+k) := by
  filter_upwards [eventually_ge_atTop 30,Sun.absorb hc (Real.log 8),
    Sun.absorb hc (overhead C),
    Sun.absorb hb ((2*charge (Dock.pairRate (Dock.demand (C+432))) +
      Real.log 27+1+rate+27*C)/2)] with k hk he hh ht
  intro d hd
  have hl : 1 ≤ ((2^k:ℕ):ℝ) := by push_cast; exact one_le_pow₀ (by norm_num)
  exact ⟨Nat.pow_le_pow_right (by decide) hk,small he,by linarith [Real.log_nonneg hl],
    long hb hl hd.2.2.1 ht⟩

end XY.Square.Mast
