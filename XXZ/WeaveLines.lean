module

public import XXZ.WeaveSchedule

/-!
# Common full lines in two neighboring trimmed blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}

def omitAt (R : Point → Finset Point) (x y : Point) := y ∉ R x

theorem Trim.leftout (hr : Trim N m b R) (hx : Tile.Grid N x) :
    (Tile.grid m \ R x).card ≤ 2*b := by
  rw [card_sdiff_of_subset (hr.sub x hx),grid_card]
  have := hr.size x hx
  omega

theorem Trim.common (hr : Trim N m b R) (hb : 4*b < m)
    (hx : Tile.Grid N x) (hy : Tile.Grid N y) (f : Point → ℕ) :
    ∃ i < m, Clean m (omitAt R x) f i ∧ Clean m (omitAt R y) f i := by
  let U := ((Tile.grid m \ R x) ∪ (Tile.grid m \ R y)).image f
  have hu : U.card < (Finset.range m).card := by
    rw [card_range]
    exact card_image_le.trans_lt ((card_union_le ..).trans_lt
      ((Nat.add_le_add (hr.leftout hx) (hr.leftout hy)).trans_lt (by omega)))
  obtain ⟨i,hi,he⟩ := not_subset.mp (fun h => hu.not_ge (card_le_card h))
  refine ⟨i,mem_range.mp hi,?_,?_⟩
  · intro j hj hq hj'
    exact he (mem_image.mpr ⟨j,mem_union_left _ (mem_sdiff.mpr ⟨mem_grid.mpr hj,hj'⟩),hq⟩)
  intro j hj hq hj'
  exact he (mem_image.mpr ⟨j,mem_union_right _ (mem_sdiff.mpr ⟨mem_grid.mpr hj,hj'⟩),hq⟩)

theorem Trim.diam (hr : Trim N m b R) (hb : 4*b < m) (hx : Tile.Grid N x) :
    Diameter (Steps (Kept m (omitAt R x))) (4*m) (Kept m (omitAt R x)) := by
  obtain ⟨a,ha,hu,_⟩ := hr.common hb hx hx Prod.fst
  obtain ⟨d,hd,hv,_⟩ := hr.common hb hx hx Prod.snd
  intro i j hi hj
  have hi' : Chain (Steps (Kept m (omitAt R x))) (m+m) i (a,d) := by
    rcases hi.2 with h|h
    · exact (along h hi.1.1 hi.1.2 hd).cat (across hv hd hi.1.1 ha)
    exact (across h hi.1.2 hi.1.1 ha).cat (along hu ha hi.1.2 hd)
  have hj' : Chain (Steps (Kept m (omitAt R x))) (m+m) (a,d) j := by
    rcases hj.2 with h|h
    · exact (across hv hd ha hj.1.1).cat (along h hj.1.1 hd hj.1.2)
    exact (along hu ha hd hj.1.2).cat (across h hj.1.2 ha hj.1.1)
  exact (hi'.cat hj').increase (by omega)

theorem entire (he : R x = Tile.grid m) (hi : Tile.Grid m i) : Kept m (omitAt R x) i := by
  refine ⟨hi,Or.inl ?_⟩
  intro j hj _ hl
  exact hl (he.symm ▸ mem_grid.mpr hj)

theorem axes (hx : Tile.Grid N x) (hy : Tile.Grid N y) :
    Chain (Steps (Tile.Grid N)) (N+N) x y :=
  (Tile.line (fun i => (i,x.2)) (fun _ hi => ⟨hi,hx.2⟩)
    (fun i j hi hj => by simp [Adj]; omega) hx.1 hy.1).cat
  (Tile.line (fun i => (y.1,i)) (fun _ hi => ⟨hy.1,hi⟩)
    (fun i j hi hj => by simp [Adj]; omega) hx.2 hy.2)

end XY.Square.Weave
