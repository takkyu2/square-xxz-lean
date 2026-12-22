module

public import XXZ.WakeClimb

/-!
# Uniform passage test at the matching width
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

theorem match_pass (h : Setup M l i y) (hr : depth l i ≤ M.k)
    (hk : scaleRate M.k ≤ rank i) : Keel.works M (depth l i) (1/2) y := by
  have hb : radius l i ≤ M.B :=
    (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hr).trans_eq M.scene.size.symm
  intro p hp D
  obtain ⟨F,hf,hy,hx⟩ := climb h hb hp D
  refine ⟨F,hf,hy,hx.restrict M.hw M.hz hk ?_⟩
  rintro _ u ⟨U,hU,z,rfl,j,hj,hp,he⟩
  refine ⟨U,hU,z,rfl,j,hj,?_,lt_of_lt_of_le he (mul_le_mul_of_nonneg_right
    (pay_lo i) (by positivity))⟩
  exact fun n hn => ⟨(hp n hn).1,(need_hi h.low _ _).trans (hp n hn).2⟩

def base (m e y d : ℝ) (k l : ℕ) :=
  ∀ᶠ L : ℕ in atTop, ∀ᶠ β : ℝ in atTop, ∃ g : ℕ, 0 < g ∧ ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] (M : Board L N),
    M.k = k → M.B = 2^k → M.R = (2^k)^4 → M.d = d → M.m = m → M.e = e →
    M.β = β → g ∣ M.n → M.mesh*M.n = 1 → Wide L N M.n M.R →
    core M l y

def micro (m e : ℝ) :=
  ∃ l, 32 ≤ l ∧ big l e ∧ ∃ y, 0 < y ∧
    ∀ᶠ k : ℕ in atTop, ∀ d, Ridge.Shell d k → base m e y d k l

end XY.Square.Wake
