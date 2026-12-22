module

public import XXZ.ShoreWalk

/-!
# Buffered exterior prescriptions for every coarse cell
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

def buffered (r : Layout L N) (D : Finset r.Blocks) :=
  Dike.around r (Dike.around r D)

theorem pad_sub (r : Layout L N) (D : Finset r.Blocks) :
    Region.pad r D ⊆ Dike.around r D := by
  intro x hx
  rcases (mem_filter.mp hx).2 with h|h
  · exact Dike.inside r D h
  exact (Dike.around_mem r D).mpr ⟨_,h,close_next r x⟩

structure Ground (s : Tower k p q) (a : Tower j q r) (D : Finset r.Blocks)
    (u : Story L N) (G : r.Blocks → Component u) (P : p.Blocks → Component u) : Prop where
  safe : Consensus r D u G
  tie : ∀ i, a.up (s.up i) ∉ D → P i = G (a.up (s.up i))

variable {P : p.Blocks → Component u}

theorem Ground.outer (h : Ground s a D u G P) :
    Consensus r (Dike.around r D) u G :=
  ⟨fun i hi => h.safe.cap i (fun he => hi (Dike.inside r D he)),
    fun i j hi => h.safe.agree i j (fun he => hi (Dike.inside r D he))⟩

end XY.Square.Shore
