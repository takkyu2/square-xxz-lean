module

public import XXZ.ShoreBuffer

/-!
# Retaining the original label except for explicit exterior requests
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

structure Binding (ho : 2 ∣ L+3) (r : Layout L N) (D : Finset r.Blocks)
    (u : Story L N) (G : r.Blocks → Component u) (θ : Brook.Loop u → Component u) : Prop where
  own : ∀ l i, Requests r (Dike.around r D) u l i → θ l = G i
  fixed : ∀ l, winding ho (Region.turns u) l 0 ≠ 0 → θ l = Region.parent u l
  changed : ∀ l, θ l ≠ Region.parent u l → ∃ i, Requests r (Dike.around r D) u l i

theorem Ground.bind (h : Ground s a D u G P) (hn : 4 ≤ r.t.count) (ho : 2 ∣ L+3) :
    ∃ θ, Binding ho r D u G θ := by
  have hc := h.outer.coherent (ho:=ho) hn
  have hh (l : Brook.Loop u) :
      ∃ x, (∀ i, Requests r (Dike.around r D) u l i → x = G i) ∧
        (winding ho (Region.turns u) l 0 ≠ 0 → x = Region.parent u l) ∧
        (x ≠ Region.parent u l → ∃ i, Requests r (Dike.around r D) u l i) := by
    by_cases he : ∃ i, Requests r (Dike.around r D) u l i
    · obtain ⟨x,hu,hv⟩ := hc.choose l
      exact ⟨x,hu,hv,fun _ => he⟩
    exact ⟨Region.parent u l,fun i hi => (he ⟨i,hi⟩).elim,fun _ => rfl,fun h => (h rfl).elim⟩
  choose θ h₁ h₂ h₃ using hh
  exact ⟨θ,h₁,h₂,h₃⟩

end XY.Square.Shore
