module

public import XXZ.KeelStock

/-!
# Remaining local requirements at a scale between the fourth root and the square root
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

def works (M : Board L N) (l : ℕ) (a y : ℝ) :=
  ∀ p : Layout L N, Sleet.Fits p M.n (2^l) →
    ∀ (_ : Tower (M.k-l) p M.p),
    ∃ F : Test L N, (∀ u P z, 0 ≤ F u P z) ∧ Rebate M F y ∧
      Rare M.weight M.norm (scaleRate M.k) (missed M p (2^l) a F)

def gets (m e a y d : ℝ) (k l : ℕ) :=
  ∀ᶠ L : ℕ in atTop, ∀ᶠ β : ℝ in atTop, ∃ g : ℕ, 0 < g ∧ ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] (M : Board L N),
    M.k = k → M.B = 2^k → M.R = (2^k)^4 → M.d = d → M.m = m → M.e = e →
    M.β = β → g ∣ M.n → M.mesh*M.n = 1 → Wide L N M.n M.R →
    works M l a y

def deals (m e : ℝ) :=
  ∃ a y : ℝ, 0 < a ∧ 0 < y ∧ ∀ᶠ k : ℕ in atTop,
    ∃ l, 2*l ≤ k ∧ k ≤ 4*l ∧ ∀ d, Ridge.Shell d k → gets m e a y d k l

theorem internal (ha : l ≤ M.k) :
    ∃ p, Sleet.Fits p M.n (2^l) ∧ Nonempty (Tower (M.k-l) p M.p) := by
  have hs := M.scene.fine
  rw [M.scene.size,show 2^M.k = Dawn.scale (2^l) (M.k-l) by
    rw [Dawn.scale,← pow_add,Nat.sub_add_cancel ha]] at hs
  exact Tower.refine_layout hs

end XY.Square.Keel
