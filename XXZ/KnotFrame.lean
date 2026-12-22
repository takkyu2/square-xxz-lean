module

public import XXZ.RackSame

/-!
# Interface for simultaneous replacements in disjoint regions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Knot

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Spool

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {B H z : ℕ} [NeZero H] {h : p.t.width=z*H} {w : Fin z}
  {j k : p.Blocks} {A : Finset p.Blocks} {e : Edge L} {x y : Site L}
  {r l : ℕ} {φ ψ : Film L N}

def acts (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (i : Fin N) (x : Site L) :=
  ∃ j ∈ A, ∃ r, r < 2*H ∧ Reel.clock h j w r=i ∧ x ∈ Loft.area p j B

def interior (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (i : Fin N) (x : Site L) :=
  ∃ j ∈ A, ∃ r, 0 < r ∧ r < 2*H ∧ Reel.clock h j w r=i ∧ x ∈ Loft.area p j B

structure Patch (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (u v : Story L N) : Prop where
  uniq : ∀ j ∈ A, ∀ k ∈ A, ∀ r, r < 2*H → ∀ l, l < 2*H →
    Reel.clock h j w r=Reel.clock h k w l → ∀ x ∈ Loft.area p j B, x ∈ Loft.area p k B →
      j=k ∧ r=l
  src : ∀ j ∈ A, enclosed (Loft.area p j B) u (Reel.clock h j w) (2*H)
  dst : ∀ j ∈ A, enclosed (Loft.area p j B) v (Reel.clock h j w) (2*H)
  same : ∀ j ∈ A, ∀ σ τ,
    chain (fun _ => True) (part (Loft.area p j B) u (Reel.clock h j w)) (2*H) σ τ ↔
    chain (fun _ => True) (part (Loft.area p j B) v (Reel.clock h j w)) (2*H) σ τ
  away : ∀ i x, ¬acts B h A w i x → ∀ e, Walls.incident e x →
    (u i=some (e,true) ↔ v i=some (e,true))

theorem Patch.symm (d : Patch B h A w u v) : Patch B h A w v u :=
  ⟨d.uniq,d.dst,d.src,fun j hj σ τ => (d.same j hj σ τ).symm,
    fun i x hx e he => (d.away i x hx e he).symm⟩

end XY.Square.Knot
