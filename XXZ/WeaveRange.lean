module

public import XXZ.WeaveRow

/-!
# Gluing far apart large blocks at a cost of two previous widths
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

theorem row_in (hx : Tile.Grid N x) (hd : d ≤ N) : row N d x ⊆ Tile.grid N :=
  fun _ hi => mem_grid.mpr (row_mem hx hd hi).1

theorem Plot.rows (hp : Plot V (beds N m) T n s) (h : Scene ψ j T D c n σ)
    (ha : 0 < a) (hk : 0 < k) (hr : Trim N m b R) (hu : 2*b < m*m)
    (hb : 4*(b:ℝ) ≤ r^2*(m*m:ℝ)) (hx : Tile.Grid N x) (hy : Tile.Grid N y) (hd : d ≤ N)
    (he : checked ψ V (row N d x ×ˢ Tile.grid m) (row N d y ×ˢ Tile.grid m) a r k σ) :
    Span (mark ψ j D σ V) (fee a c k) (cut (row N d x) m R) (cut (row N d y) m R) := by
  have hx' := row_in hx hd
  have hy' := row_in hy hd
  by_cases hz : Disjoint (row N d x ×ˢ Tile.grid m) (row N d y ×ˢ Tile.grid m)
  · exact hp.span h ha hk (row_sub hx hd _) (row_sub hy hd _) hz (hr.remain hx' hb) (hr.remain hy' hb) he
  obtain ⟨⟨i,l⟩,hi,hl⟩ := not_disjoint_iff.mp hz
  have h₁ := (mem_product.mp hi).1
  have h₂ := (mem_product.mp hl).1
  obtain ⟨z,hz⟩ := hr.live hu (mem_grid.mp (hx' h₁))
  exact ⟨(i,z),(hr.mem hx').mpr ⟨h₁,hz⟩,(i,z),(hr.mem hy').mpr ⟨h₂,hz⟩,
    le_mul_of_one_le_left (value_pos h.floor.le) (fee_ge ha h.price k)⟩

def Spread (g : Point × Point → ℝ) (N : ℕ) (R : Point → Finset Point) (d : ℕ) (t : ℝ) :=
  ∀ x y, Tile.Grid N x → Tile.Grid N y → Range d x y →
    ∀ i ∈ R x, ∀ l ∈ R y, g (x,i) ≤ t*g (y,l)

theorem Spread.one (hs : ∀ i, Tile.Grid N i → Strip g t i (R i)) :
    Spread g N R 1 t := by
  intro x y hx _ h
  rw [h.eq.symm]
  exact hs x hx

theorem Spread.mono (hg : ∀ z, 0 ≤ g z) (hs : Spread g N R d t) (ht : t ≤ c) :
    Spread g N R d c := fun x y hx hy h i hi l hl =>
  (hs x y hx hy h i hi l hl).trans (mul_le_mul_of_nonneg_right ht (hg _))

theorem Spread.glue (hs : Spread g N R d t) (hr : Trim N m b R) (hd : d ≤ N)
    (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : ∀ x y, Tile.Grid N x → Tile.Grid N y → Range u x y →
      Span g c (cut (row N d x) m R) (cut (row N d y) m R)) :
    Spread g N R u (t*(c*t)) := by
  intro x y hx hy h i hi j hj
  obtain ⟨⟨x',i'⟩,hi',⟨y',j'⟩,hj',hw⟩ := he x y hx hy h
  obtain ⟨h₁,h₂⟩ := (hr.mem (row_in hx hd)).mp hi'
  obtain ⟨h₃,h₄⟩ := (hr.mem (row_in hy hd)).mp hj'
  obtain ⟨hx',hxl⟩ := row_mem hx hd h₁
  obtain ⟨hy',hyl⟩ := row_mem hy hd h₃
  rw [mul_assoc t,mul_assoc c]
  exact (hs x x' hx hx' hxl i hi i' h₂).trans (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left (hs y' y hy' hy hyl.symm j' h₄ j hj) hc)) ht)

end XY.Square.Weave
