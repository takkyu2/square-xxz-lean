module

public import XXZ.BankCosts

/-!
# A directed strand step crosses at most one cell face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cape

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk Bank Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def Link (p : Layout L N) (x y : p.Blocks) :=
  x=y ∨ (∃ d, y=x+arrow p d) ∨ (∃ d, x=y+arrow p d)

theorem Link.flip {x y : p.Blocks} (h : Link p x y) : Link p y x :=
  h.elim (fun he => .inl he.symm) (fun hs => .inr hs.symm)

theorem Link.near {x y : p.Blocks} (h : Link p x y) : Region.Close p x y := by
  rcases h with rfl|⟨d,rfl⟩|⟨d,rfl⟩
  · exact Dawn.self ..
  · exact Reef.neighbor ..
  exact (Reef.neighbor ..).swap

theorem link_time (p : Layout L N) (i : Fin N) (x : Site L) :
    Link p (zone p i x) (zone p (i+1) x) :=
  (zone_time p i x).elim (fun h => .inl h.symm) (fun h => .inr (.inl ⟨_,h⟩))

theorem link_edge (p : Layout L N) (i : Fin N) (e : Edge L) :
    Link p (zone p i e.1) (zone p i (tip e)) :=
  (zone_edge p i e).elim (fun h => .inl h.symm) (fun h => .inr (.inl ⟨_,h⟩))

theorem link_plain (p : Layout L N) (ho : 2 ∣ L+3) (i : Fin N) (x : Site L) :
    Link p (loc p (enter ho i x)) (loc p (leave ho i x)) := by
  unfold loc enter leave
  split
  · exact link_time ..
  exact (link_time ..).flip

end XY.Square.Cape
