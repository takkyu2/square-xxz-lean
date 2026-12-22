module

public import XXZ.WeaveLines

/-!
# Joining trimmed cells by paths of length linear in the number of crossed blocks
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

def core (R : Point → Finset Point) (m : ℕ) (x : Point) (z : Point × Point) :=
  z.1 = x ∧ Kept m (omitAt R x) z.2

def live (N m : ℕ) (R : Point → Finset Point) (z : Point × Point) :=
  z ∈ beds N m ∧ z.2 ∈ R z.1

def meet (N m : ℕ) (R : Point → Finset Point) (z u : Point × Point) :=
  live N m R z ∧ live N m R u ∧ Adj 1 (coord m z) (coord m u)

theorem live_of (hx : Tile.Grid N x) (hi : Kept m (omitAt R x) i) :
    live N m R (x,i) :=
  ⟨mem_product.mpr ⟨mem_grid.mpr hx,mem_grid.mpr hi.1⟩,not_not.mp hi.good⟩

theorem Trim.diameter (hr : Trim N m b R) (hb : 4*b < m) (hx : Tile.Grid N x) :
    Diameter (meet N m R) (4*m) (core R m x) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ ⟨hu,hi⟩ ⟨hv,hj⟩
  change u = x at hu
  change v = x at hv
  subst u v
  have hh : Chain (meet N m R) (4*m*1) (x,i) (x,j) := by
    apply (hr.diam hb hx i j hi hj).map (fun l => (x,l))
    rintro a d ⟨ha,hd,he⟩
    exact .put ⟨live_of hx ha,live_of hx hd,loc_adj he _ 1⟩ (.stop _)
  rwa [Nat.mul_one] at hh

theorem Trim.join (hr : Trim N m b R) (hb : 4*b < m) (hx : Tile.Grid N x) (hy : Tile.Grid N y)
    (h : Adj 1 x y) : Touch (meet N m R) (core R m x) (core R m y) := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := hr.common hb hx hy Prod.fst
  obtain ⟨d,hd,hd₁,hd₂⟩ := hr.common hb hx hy Prod.snd
  have had : Adj (1*m) (origin m x) (origin m y) := by rw [one_mul]; exact loc_adj h _ _
  obtain ⟨i,l,hi,hl,hi',hl',he⟩ := align had (by omega) a d ha hd
  have hiu : Kept m (omitAt R x) i :=
    ⟨hi,hi'.imp (fun h => by rw [h]; exact ha₁) (fun h => by rw [h]; exact hd₁)⟩
  have hlv : Kept m (omitAt R y) l :=
    ⟨hl,hl'.imp (fun h => by rw [h]; exact ha₂) (fun h => by rw [h]; exact hd₂)⟩
  exact ⟨(x,i),(y,l),⟨rfl,hiu⟩,⟨rfl,hlv⟩,live_of hx hiu,live_of hy hlv,he⟩

def length (N m : ℕ) := (N+N)*(4*m+1)+4*m

theorem Trim.road (hr : Trim N m b R) (hb : 4*b < m) (hx : Tile.Grid N x) (hy : Tile.Grid N y)
    (h₁ : R x = Tile.grid m) (h₂ : R y = Tile.grid m) (hi : Tile.Grid m i) (hl : Tile.Grid m l) :
    Chain (meet N m R) (length N m) (x,i) (y,l) := by
  refine Tile.through (U:=core R m) (axes hx hy) ?_ (hr.diameter hb hy) _ _
    ⟨rfl,entire h₁ hi⟩ ⟨rfl,entire h₂ hl⟩
  rintro u v ⟨hu,hv,h⟩
  exact ⟨hr.diameter hb hu,hr.join hb hu hv h⟩

end XY.Square.Weave
