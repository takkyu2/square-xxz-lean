module

public import XXZ.WeaveRoad

/-!
# Lift a chain of comparable cells to a physical one-particle route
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
variable {y₀ : Site L}

theorem Board.go (hp : Board V T N m ℓ) (h : Scene ψ j T D c (4*ℓ) σ)
    (hx : live N m R (x,i)) (hy : live N m R (y,l)) (hj : j ∈ V (x,i)) (he : y₀ ∈ V (y,l))
    (hc : 1 ≤ t) (ht : t*D < 1) (hs : Spread (mark ψ j D σ V) N R N t)
    (hh : Chain (meet N m R) u (x,i) (y,l)) :
    Reaches ψ t (arcs (4*ℓ) T) (u+2) j y₀ σ := by
  intro hj' hy'
  have hx' := mem_grid.mp (mem_product.mp hx.1).1
  have hl (v : Point × Point) (hv : live N m R v) : ∃ z ∈ V v, Ready ψ t j σ z := by
    have hv' := mem_grid.mp (mem_product.mp hv.1).1
    apply return_ready (zero_le_one.trans hc) ht _ (h.full σ)
    exact (anchor hj' hj).trans (hs _ _ hx' hv' (Range.of_grid hx' hv') i hx.2 _ hv.2)
  choose! w hw hr using hl
  let P := route ψ t j σ (arcs (4*ℓ) T)
  have hT (v) (hv : live N m R v) := hp.sub _ hv.1 (hw v hv)
  have h₁ : P j (w (x,i)) := by
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h.inside,hT _ hx⟩,hp.near _ hx.1 _ hj _ (hw _ hx)⟩,
      ⟨by simp [toggle,hj'],?_⟩,(hr _ hx).1⟩
    rw [lift_eq,toggle_twice]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  have h₂ : P (w (y,l)) y₀ :=
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hT _ hy,hp.sub _ hy.1 he⟩,hp.near _ hy.1 _ (hw _ hy) _ he⟩,
      hr _ hy,by rw [Height.off (Height.diff hj' hy').symm,hy']⟩
  have h₃ : Chain P (u*1) (w (x,i)) (w (y,l)) := by
    refine hh.map w ?_
    rintro a d ⟨ha,hd,hq⟩
    exact .put ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hT _ ha,hT _ hd⟩,
        hp.link _ ha.1 _ hd.1 hq _ (hw _ ha) _ (hw _ hd)⟩,
      hr _ ha,(hr _ hd).1⟩ (.stop _)
  rw [Nat.mul_one] at h₃
  exact .put h₁ (h₃.cat (.put h₂ (.stop _)))

theorem Board.follow (hp : Board V T N m ℓ) (h : Scene ψ j T D c (4*ℓ) σ)
    (ha : 0 < a) (hu : 4*b < m) (hu' : 2*b < m*m)
    (hd : 0 < d) (hk : d ≤ k) (hx : Tile.Grid N x) (hy : Tile.Grid N y)
    (hi : Tile.Grid m i) (hl : Tile.Grid m l) (hj : j ∈ V (x,i)) (he : y₀ ∈ V (y,l))
    (hc : 1 ≤ t) (ht : t*D < 1)
    (hw : Stage V ψ a r N m b k d x y σ)
    (hs : ∀ R, Trim N m b R → (∀ i, Tile.Grid N i → Strip (mark ψ j D σ V) (fee a c k) i (R i)) →
      Spread (mark ψ j D σ V) N R N t) :
    Reaches ψ t (arcs (4*ℓ) T) (length N m+2) j y₀ σ := by
  obtain ⟨R,hr,h₁,h₂,h₃⟩ := hp.toPlot.trim h ha hd hk (by omega) hw
  exact hp.go h (live_of hx (entire h₁ hi)) (live_of hy (entire h₂ hl)) hj he hc ht (hs R hr h₃)
    (hr.road hu hx hy h₁ h₂ hi hl)

end XY.Square.Weave
