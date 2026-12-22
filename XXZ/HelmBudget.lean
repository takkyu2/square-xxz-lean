module

public import XXZ.HelmRoad

/-!
# Uniform length bound along a spatial walk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Helm

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

variable {A : Finset (Site L)} {k : ℕ}

def budget (k n : ℕ) := 3+(n+1)*(2*(k+1)+2)

theorem basic (k n : ℕ) : 3+2*(k+1) ≤ budget k n := by
  unfold budget; nlinarith

theorem extra (k n : ℕ) : budget k n + 2 + 2*(k+1) ≤ budget k (n+2) := by
  unfold budget; nlinarith

theorem Map.forward (h : Map A X k) (hy : y ∈ A)
    (he : inside X e) (h₁ : ¬Walls.incident e x) (h₂ : ¬Walls.incident e y)
    (hne : y ≠ x) (hh : Walk A x y n) :
    can X e x y (budget k n) := by
  induction n using Nat.strong_induction_on generalizing x e with
  | ind n ih =>
    cases hh with
    | stop => exact (hne rfl).elim
    | @step x b _ f l hx hf ht =>
      by_cases hb : y=b
      · subst b
        exact (immediate h₁ h₂ hf (hf.inside (h.sub hx) (h.sub hy))).mono
          (le_trans (by omega) (basic ..))
      cases ht with
      | stop => exact (hb rfl).elim
      | @step b a _ g m hb' hg ha =>
        by_cases he' : y=a
        · subst a; exact (h.two hx hy he h₁ h₂ hf hg hb').mono (basic ..)
        by_cases hx' : x=a
        · subst a
          exact (ih m (by omega) he h₁ h₂ hne ha).mono (by change budget k m ≤ budget k (m+2); have := extra k m; omega)
        have hs := ih m (by omega) (hf.inside (h.sub hx) (h.sub hb'))
          (hf.avoid (Ne.symm hx') hg.distinct.symm) (hf.avoid hne hb) he' ha
        exact (h.march hx hy he h₁ h₂ hf hg hb' ha.left hne hx' he' hb hs).mono (extra k m)

end XY.Square.Helm
