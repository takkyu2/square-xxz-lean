module

public import XXZ.SailStock

/-!
# One fixed color class of loops and one fixed set of fine cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sail

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {T : Finset (Brook.Loop u)} {I : Finset M.p.Blocks}

def picked (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool)
    (b : Bool) (u : Story L N) :=
  (M.selected W f u).filter (fun l => M.φ u (Region.parent u l) = b)

def openSet (M : Board L N) (W : Finset M.r.Blocks) (H : Finset M.p.Blocks)
    (f : M.p.Blocks → Bool) (b : Bool) :=
  univ.filter fun i => M.inner W i ∧ i ∉ H ∧ b ≠ f i

theorem room_of_layer (h : M.layer W H f u) (b : Bool) :
    Room M u (picked M W f b u) (openSet M W H f b) := by
  constructor
  · intro i hi he
    obtain ⟨_,hb,hn,_⟩ := mem_filter.mp hi
    apply hn
    rw [h.2.1]
    rw [Board.inner,Board.outer,Bay.inner_eq] at hb
    exact mem_filter.mpr ⟨mem_univ _,hb,he⟩
  intro l hl i hi he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hi
  apply hn
  rw [← (mem_filter.mp hl).2,he,h.2.2 i hb]

theorem of_interest (h : interesting M W H f u z) {b : Bool}
    (hb : M.φ u (atMark u z) = b) :
    pool M u (picked M W f b u) (openSet M W H f b) z := by
  subst b
  exact ⟨mem_filter.mpr ⟨h.2.2.1,rfl⟩,mem_filter.mpr ⟨mem_univ _,h.1,h.2.1,h.2.2.2⟩⟩

end XY.Square.Sail
