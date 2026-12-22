module

public import XXZ.KnotOther

/-!
# Two-way relation of old and new strand colors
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

def agrees (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (φ ψ : Film L N) :=
  ∀ i x, ¬interior B h A w i x → φ i x=ψ i x

def relation (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (u v : Story L N) (a b : Mark L N) :=
  ∀ φ ψ, Crown.Valid (Region.turns u) φ → Crown.Valid (Region.turns v) ψ →
    agrees B h A w φ ψ → φ a.1 a.2=ψ b.1 b.2

theorem Patch.out (d : Patch B h A w u v) :
    Cord.lift u v (relation B h A w u v) := by
  intro φ hφ
  obtain ⟨C,hc⟩ := d.choose hφ
  have hg := d.valid hc hφ
  exact ⟨_,hg,fun _ _ hr => hr φ _ hφ hg (fun _ _ ha => (pastes ha).symm)⟩

theorem Patch.back (d : Patch B h A w u v) :
    Cord.lift v u (flip (relation B h A w u v)) := by
  intro ψ hψ
  obtain ⟨C,hc⟩ := d.symm.choose hψ
  have hg := d.symm.valid hc hψ
  exact ⟨_,hg,fun _ _ hr => (hr _ ψ hg hψ (fun _ _ ha => pastes ha)).symm⟩

theorem fixed (ha : ¬interior B h A w i x) : relation B h A w u v (i,x) (i,x) :=
  fun _ _ _ _ he => he i x ha

end XY.Square.Knot
