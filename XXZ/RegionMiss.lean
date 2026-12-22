module

public import XXZ.RegionFixed

/-!
# A component missing a time layer has zero charge on every cut
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {D A : Finset p.Blocks}

theorem avoided (h : A.card < p.t.count) :
    ∃ i : Fin N, ∀ x, zone p i x ∉ A := by
  have hv : (A.image Prod.fst).card < (univ : Finset (Fin p.t.count)).card :=
    card_image_le.trans_lt (by simpa using h)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hv
  refine ⟨slot p.t.size (a,0),fun x hx => ha (mem_image.mpr ⟨_,hx,?_⟩)⟩
  exact index_eq ..

theorem short_zero (ha : Tracks.Piece (move p) D A) (h : UniformOut p D v)
    (hs : StillOut p D v) (he : Even p.x.width) (hv : Crown.Valid u v)
    (hl : A.card < p.t.count) (i : Fin N) : sector ho p v i (take A) = 0 := by
  obtain ⟨j,hj⟩ := avoided hl
  rw [sector_fixed ha h hs he hv i,← sector_fixed ha h hs he hv j,sector]
  simp [take,hj]

omit [NeZero N] in
theorem supported (h : UniformOut p D v) (he : Even p.x.width) (i : Fin N) :
    sector ho p v i (take D) = 2*particle (dye ho (v i)) := by
  rw [← sector_full ho p v i]
  exact h.remove he i fun x hx => by simp [take,hx]

end XY.Square.Region
