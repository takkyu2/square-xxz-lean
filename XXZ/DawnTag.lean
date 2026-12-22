module

public import XXZ.DawnEmbed

/-!
# Persistence of a dominant tag through one change of scale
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

abbrev Tags (p : Layout L N) := ∀ u : Story L N, p.Blocks → Component u

structure Shines (m e : ℝ) (A : Tags p) (i : p.Blocks) (u : Story L N) : Prop where
  large : m-e ≤ Facet.fraction (p.assignment u i) (A u i)
  minor : ∀ a ≠ A u i, Facet.fraction (p.assignment u i) a ≤ e
  onward : ∀ j, Close p i j → A u i = A u j

def fault (m e : ℝ) (A : Tags p) (i : p.Blocks) (u : Story L N) := ¬ Shines m e A i u

variable {m e : ℝ} {A : Tags p} {D : Tags q} {i : p.Blocks}

theorem Shines.up (h : Split p q) (hm : 9*e < m) (hs : Shines m e A i u)
    (ht : Shines m e D (h.up i) u) : A u i = D u (h.up i) := by
  by_contra hn
  linarith [hs.large,h.bound u (A u i) i,ht.minor (A u i) hn]

theorem Shines.exists_mark (hm : e < m) (hs : Shines m e A i u) :
    ∃ z, loc p z = i ∧ atMark u z = A u i := by
  by_contra! hn
  have hz (j : p.Inner) : p.assignment u i j ≠ A u i := hn _ (zone_pos p i j)
  have hh := hs.large
  simp only [Facet.fraction,share,ite_eq_right (hz _),sum_const_zero,zero_div] at hh
  linarith

end XY.Square.Dawn
