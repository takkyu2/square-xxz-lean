module

public import XXZ.ShoreBind

/-!
# A recolored strand agrees everywhere with the local owner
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

theorem Binding.matches (h : Binding ho r D u G θ) (hG : Ground s a D u G P)
    (hc : θ (loopAt u z) ≠ atMark u z) : θ (loopAt u z) = P (loc p z) := by
  obtain ⟨i,hi⟩ := h.changed (loopAt u z) hc
  have ht := h.own _ _ hi
  obtain ⟨hn,y,hy,he⟩ := hi
  have hd : i ∉ D := fun hx => hn (Dike.inside r D hx)
  have hx : Region.Close r i (loc r z) := by
    by_contra h'
    exact hc (ht.trans ((hG.safe.cap i hd y z hy he h').symm.trans (same_record he)))
  have ho' : loc r z ∉ D := fun h' => hn ((Dike.around_mem r D).mpr ⟨_,h',hx⟩)
  rw [hG.tie _ (by rwa [s.at_mark,a.at_mark]),s.at_mark,a.at_mark,ht,hG.safe.agree _ _ hd hx]

theorem Binding.different (h : Binding ho r D u G θ) (hG : Ground s a D u G P)
    (hx : (φ ∘ θ) (loopAt u z) ≠ (φ ∘ P) (loc p z)) :
    θ (loopAt u z) = atMark u z ∧ atMark u z ≠ P (loc p z) := by
  have he : θ (loopAt u z) = atMark u z :=
    byContradiction fun hh => hx (congrArg φ (h.matches hG hh))
  exact ⟨he,fun hh => hx (congrArg φ (he.trans hh))⟩

end XY.Square.Shore
