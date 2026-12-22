module

public import XXZ.KiteSpread

/-!
# Linear tests simultaneously valid at fixed width and tolerance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def probe (B : ℕ) (a : ℝ) := a/(10^6*(B:ℝ)^2)
def rate (B : ℕ) (a : ℝ) := a^2*B/10^10
def size (p : Layout L N) := (Fintype.card p.Blocks : ℝ)

structure Lab (L N n : ℕ) [NeZero N] (β d : ℝ) : Prop where
  axis : 0 < d
  heat : 0 < β
  exactTime : dt N * β * n = 1

structure Scale (L N n B : ℕ) [NeZero N] (β d a : ℝ) : Prop extends Lab L N n β d where
  tall : (B:ℝ)^3 ≤ β
  low : 0 < a
  high : a ≤ 1
  large : 10^12 ≤ a^2*B
  test : ∀ ho : 2 ∣ L+3, Once (1/2) (1+d) β ho N B (3*probe B a) 64

theorem scale_test (hd : 0 < d) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < B) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ ho : 2 ∣ L+3,
      Once (1/2) (1+d) β ho N B (3*probe B a) 64 := by
  by_cases h : 2 ∣ L+3
  · have hc : 4/(1+d) ≤ 64 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [Sleet.once (by norm_num : (0:ℝ) < 1/2) (by linarith : 2*(1/2:ℝ) < 1+d)
      hβ (show 0 < 3*probe B a by unfold probe; positivity) hb hc h] with N hn
    intro _ _
    exact hn
  apply Eventually.of_forall
  intro N _ hn
  exact (h hn).elim

theorem identity (hl : Lab L N n β d) : β*(n:ℝ) = N := by
  have he := hl.exactTime
  rw [dt,mul_assoc] at he
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  field_simp at he
  exact he

end XY.Square.Kite
