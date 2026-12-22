module

public import XXZ.ShoreChange

/-!
# The exterior layer guards both fine and coarse interfaces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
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

def Coincide (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks) (f : p.Blocks → Bool)
    (P : p.Blocks → Component u) (φ : Component u → Bool) :=
  ∀ i, (Shore.inside a W ∘ s.up) i → f i = φ (P i)

theorem Ground.rounded (hG : Ground s a D u G P) (hf : Coincide s a W f P φ)
    (hg : Approx s (Shore.inside a W) f g) {i : q.Blocks}
    (hi : a.up i ∈ W) (hx : a.up i ∉ D) :
    g i = φ (G (a.up i)) := by
  obtain ⟨j,hj,h⟩ := hg.select i
  rw [h,hf _ (by rwa [Function.comp_apply,Shore.inside,hj]),hG.tie _ (by rwa [hj]),hj]

theorem Ground.regular (hG : Ground s a D u G P) (hf : Coincide s a W f P φ)
    (hw : W = bulk r (buffered r D)) (hg : Approx s (Shore.inside a W) f g) :
    Reef.Regular p (Shore.inside a W ∘ s.up) f (g ∘ s.up) := by
  intro x y hx hy he
  have hn := next_out hw hx hy (a.close (s.close he))
  have ho : a.up (s.up x) ∉ D := fun h => hn (Dike.inside r D h)
  rw [hf _ hx,Function.comp_apply,hG.tie _ ho,hG.rounded hf hg hx ho]

theorem Ground.guard (hG : Ground s a D u G P) (h : Binding ho r D u G θ)
    (hf : Coincide s a W f P φ) (hw : W = bulk r (buffered r D))
    (hg : Approx s (Shore.inside a W) f g) :
    Guard q (Shore.inside a W) g u (φ ∘ θ) := by
  intro z y hx hy he
  have hn : a.up (loc q z) ∉ Dike.around r D := next_out hw hx hy (a.close he.near)
  have hh := h.own (loopAt u z) (a.up (loc q z)) ⟨hn,z,(a.at_mark z).symm,rfl⟩
  rw [Function.comp_apply,hh,hG.rounded hf hg hx (fun h => hn (Dike.inside r D h))]

end XY.Square.Shore
