module

public import XXZ.SunBusy

/-!
# Specifying one counterexample per inspected cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {A : Tags p} {j : p.Blocks} {m e : ℝ}

def escape (A : Tags p) (B : ℕ) (m e δ c : ℝ) (j : p.Blocks) (u : Story L N) :=
  light δ c u ∧ ¬busy p B j u ∧ Shines m e A j u ∧ ¬Captured p u j (A u j)

theorem any_one (hp : Sleet.Fits p n B) (h : escape A B m e δ c j u) :
    ∃ i : Fin (choices B), Shines m e A j u ∧
      Spans p (Region.turns u) (loopAt u (point p j (Region.turns u) i)) j ∧
      atMark u (point p j (Region.turns u) i) ≠ A u j := by
  obtain ⟨_,hb,hg,hn⟩ := h
  rw [Captured] at hn
  push Not at hn
  obtain ⟨z,y,hz,he,hy,ha⟩ := hn
  obtain ⟨i,h₁,h₂⟩ := cover hp hz hb
  exact ⟨i,hg,⟨⟨z,h₂.symm,hz⟩,y,(h₂.trans he).symm,hy⟩,h₁.symm ▸ ha⟩

def pick (p : Layout L N) (x : I → p.Blocks) (k : I → Fin (choices B))
    (v : Story L N) (i : I) := point p (x i) v (k i)

omit [Fintype I] in
theorem any_many [Nonempty I] (hp : Sleet.Fits p n B) (x : I → p.Blocks)
    (h : ∀ i, escape A B m e δ c (x i) u) :
    ∃ k : I → Fin (choices B), loose A x (pick p x k) m e δ c u := by
  choose k hk using fun i => any_one hp (h i)
  exact ⟨k,(h (Classical.arbitrary I)).1,hk⟩

end XY.Square.Sun
