module

public import XXZ.BayFrame

/-!
# An admissible label field for any coloring of a story
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable {P : p.Blocks → Component u} {θ : Brook.Loop u → Component u}
  {φ : Component u → Bool}

variable {H : Finset p.Blocks} {m e : ℝ} [NeZero n] [NeZero B]

def bad (n B : ℕ) [NeZero n] [NeZero B] (m e : ℝ) (p : Layout L N)
    (u : Story L N) (i : p.Blocks) := Ice.trouble n B m e p i u

def listBad (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks)
    (n B : ℕ) [NeZero n] [NeZero B] (m e : ℝ) (u : Story L N) :=
  Shore.faults p (Shore.inside (Shore.join s a) W) (bad n B m e p u)

theorem assign (hp : Sleet.Fits p n B) (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks)
    (u : Story L N) (φ : Component u → Bool) (m e : ℝ) :
    ∃ f, support s a W (listBad s a W n B m e u) f ∧
      Coincide s a W f (Ice.chosen n B e p u) φ := by
  let A := Shore.inside (Shore.join s a) W
  let g := φ ∘ Ice.chosen n B e p u
  refine ⟨clip A g,⟨mem_powerset.mpr ?_,clipped (fun i hi d =>
    congrArg φ (Ice.agree hp u i hi d))⟩,?_⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  intro i hi
  rw [inner_eq] at hi
  exact ite_eq_left (show A i from hi)

end XY.Square.Bay
