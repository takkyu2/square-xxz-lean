module

public import XXZ.MastArea

/-!
# Choosing an escaping strand while prescribing two different colors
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

def flight (M : Board L N) (i : M.r.Blocks) (u : Story L N) (l : Brook.Loop u) :=
  ∃ z, loc M.r z = i ∧ loopAt u z = l ∧ ∃ t, Run M.n M.R M.r.parity u z t

def pickedBy (M : Board L N) (u : Story L N) (i : M.r.Blocks) (g : Component u → Bool) :=
  g (M.G u i) = false ∧ ∃ l, flight M i u l ∧ g (Region.parent u l) = true

theorem choose {S : Finset M.r.Blocks} (hh : ∀ i ∈ S, lost M i u) :
    ∃ A ⊆ S, S.card ≤ 4*A.card ∧ ∃ g, ∀ i ∈ A, pickedBy M u i g := by
  refine quarter S (pickedBy M u) ?_
  intro i hi
  have hn := (hh i hi).2
  unfold Captured at hn
  push Not at hn
  obtain ⟨z,w,hz,hl,hc,he⟩ := hn
  refine ⟨Ice.atMark u z,M.G u i,he,fun g ha hb => ⟨hb,loopAt u z,?_,ha⟩⟩
  exact ⟨z,hz,rfl,span M.r.parity M.scale hl (by rwa [hz])⟩

end XY.Square.Mast
