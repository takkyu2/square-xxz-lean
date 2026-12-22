module

public import XXZ.KnotPaste

/-!
# Agreement up to both endpoints and validity inside each cell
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

variable {C : Paint p}

theorem Patch.edge (d : Patch B h A w u v) (hc : Fits B h A w φ v C)
    (hj : j ∈ A) (hr : r ≤ 2*H) (hx : x ∈ Loft.area p j B) :
    C j r x = paste B h A w φ C (Reel.clock h j w r) x := by
  by_cases h₀ : r=0
  · subst r
    rw [pastes (d.start hj hx),hc.lower j hj]
    exact Reel.clipped hx
  rcases hr.eq_or_lt with he|hl
  · subst r
    rw [pastes (d.final hj hx),hc.upper j hj]
    exact Reel.clipped hx
  exact (d.mid hj (Nat.pos_of_ne_zero h₀) hl hx).symm

theorem Patch.inside (d : Patch B h A w u v) (hc : Fits B h A w φ v C)
    (ha : acts B h A w i x) :
    Reel.site (v i) (paste B h A w φ C i) (paste B h A w φ C (i+1)) x := by
  obtain ⟨j,hj,r,hr,rfl,hx⟩ := ha
  apply Reel.insert (d.dst j hj r hr) (hc.rules j hj r hr).1 hx
  intro y hy
  rw [← clock_succ]
  exact ⟨d.edge hc hj hr.le hy,d.edge hc hj hr hy⟩

end XY.Square.Knot
