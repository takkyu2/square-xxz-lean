module

public import XXZ.CanalTest

/-!
# Toggling all pre and post colors on a component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def combine (σ τ : Config X) : Config X := fun x => xor (σ x) (τ x)

omit [Fintype X] in
theorem combine_inj (σ : Config X) : Function.Injective (combine σ) := by
  intro v w h
  funext x
  have := congrFun h x
  simp only [combine] at this
  exact (show ∀ a b c : Bool, xor a b = xor a c → b = c by decide) _ _ _ this

theorem combine_paired {l : Letter L} {a b c d : Config (Site L)} (h : Paired l a b)
    (g : Paired l c d) : Paired l (combine a c) (combine b d) := by
  cases l with
  | none => exact congrArg₂ combine h g
  | some m =>
    obtain ⟨e,m⟩ := m
    simp only [Paired] at *
    refine ⟨congrArg₂ xor h.1 g.1,congrArg₂ xor h.2.1 g.2.1,?_⟩
    cases m
    · exact congrArg₂ combine h.2.2 g.2.2
    exact fun x hx => congrArg₂ xor (h.2.2 x hx) (g.2.2 x hx)

theorem paired_quiet {m : Record L} {a b : Config (Site L)}
    (h : Paired (some m) a b) : Quiet m.1 a b := by
  rcases m with ⟨e,_|_⟩
  · have he : a = b := h.2.2
    exact fun x _ => congrFun he x
  exact h.2.2

def mixIn (v φ : Film L N) : Film L N := fun i => combine (v i) (φ i)

def step (φ : Film L N) : Film L N := fun i => φ (i+1)

theorem toggle {D : Fin N → Gate L} {v w φ : Film L N} (h : Accepts D u v w)
    (g : Crown.Valid u φ) : Accepts D u (mixIn v φ) (mixIn w (step φ)) := by
  intro i
  refine ⟨fun x hx => congrArg₂ xor ((h i).1 x hx) rfl,?_⟩
  have hg := g i
  have hh := (h i).2
  simp only [mixIn,step]
  cases hi : u i with
  | none =>
    rw [hi] at hh hg
    exact congrArg₂ combine hh hg
  | some m =>
    rw [hi] at hh hg
    simp only at hh ⊢
    split at hh
    · rename_i hc
      rw [ite_eq_left hc]
      exact fun x hx => congrArg₂ xor (hh x hx) (paired_quiet hg x hx)
    · rename_i hc
      rw [ite_eq_right hc]
      exact combine_paired hh hg

end XY.Square.Canal
