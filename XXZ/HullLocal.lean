module

public import XXZ.MastRange

/-!
# Quantifiers of the local estimates on arbitrarily fine time grids
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Hull

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail Mast
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {m e x y : ℝ} {g T : ℕ}

def localTest (m e a x y C d : ℝ) (k L : ℕ) (β : ℝ) (g N : ℕ) :=
  ∀ [NeZero N] (M : Board L N),
    M.k = k → M.B = 2^k → M.R = (2^k)^4 → M.d = d → M.m = m → M.e = e →
    M.β = β → g ∣ M.n → M.mesh*M.n = 1 → Wide L N M.n M.R →
    ∃ D : Stock M, D.Passage a ∧ D.Frequent x C ∧ D.Recovery y

def localRange (m e a x y C d : ℝ) (k : ℕ) :=
  ∀ᶠ L : ℕ in atTop, ∀ᶠ β : ℝ in atTop, ∃ g : ℕ, 0 < g ∧
    ∀ᶠ N : ℕ in atTop, localTest m e a x y C d k L β g N

def offers (m e : ℝ) :=
  ∃ a x y C : ℝ, 0 < a ∧ 0 < x ∧ 0 < y ∧ Board.unit+1 ≤ C ∧
    ∀ᶠ k : ℕ in atTop, ∀ d, Shell d k → localRange m e a x y C d k

def sample (m e c d β : ℝ) (L B N : ℕ) [NeZero B] :=
  ∀ [NeZero N] (n : ℕ) [NeZero n], Tempo β N n → ∀ p : Layout L N, Sleet.Fits p n B →
    Rare (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (c*B) (Ice.trouble n B m e p)

end XY.Square.Hull
