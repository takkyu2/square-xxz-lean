module

public import XXZ.ReelClip

/-!
# Restricting any globally admissible history to a timed square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {w : List (Record L)} {X : Finset (Site L)}
  {f : ℕ → Option (Record L)} {e : Edge L}
  {σ τ η : Config (Site L)} {Q : Config (Site L) → Prop}
  {α : Fin w.length → ℕ}

variable {c : ℕ → Fin N} {φ : Film L N}
def frames (X : Finset (Site L)) (c : ℕ → Fin N) (φ : Film L N) : ℕ → Config (Site L) :=
  fun r => clip X (φ (c r))

def enclosed (X : Finset (Site L)) (u : Story L N) (c : ℕ → Fin N) (n : ℕ) :=
  ∀ r, r < n → closed X (u (c r))

theorem record (hc : enclosed X u c n) (hs : ∀ i, c (i+1) = c i+1)
    (hφ : Crown.Valid (Region.turns u) φ) (r : ℕ) (hr : r < n) :
    Paired (Region.plain (part X u c r)) (frames X c φ r) (frames X c φ (r+1)) := by
  unfold frames
  rw [hs]
  exact restrict (hc r hr) (hφ _)

theorem read (hc : enclosed X u c n) (hs : ∀ i, c (i+1) = c i+1)
    (hφ : Crown.Valid (Region.turns u) φ)
    (ht : ∀ r, r < n → ∀ e, part X u c r=some (e,false) → Q (frames X c φ r)) :
    Helm.drive Q (scan (part X u c) n) (frames X c φ 0) (frames X c φ n) :=
  run_iff.mp ⟨_,rfl,rfl,fun r hr => ⟨record hc hs hφ r hr,ht r hr⟩⟩

end XY.Square.Reel
