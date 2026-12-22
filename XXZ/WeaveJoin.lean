module

public import XXZ.WeaveTorus

/-!
# Global absolute insertion bounds along the retained-cell chain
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
variable {K μ E δ η : ℝ}

def sideN (z : ℕ) := 2^(z^10)
def fineN (z : ℕ) := z^8
def spanN (z : ℕ) := z^50
def jumps (z : ℕ) := 4*fineN z
def extent (z : ℕ) := fineN z*(spanN z*sideN z)
def legs (z : ℕ) := length (sideN z) (spanN z)+2
def localCost (δ : ℝ) (z : ℕ) := δ^(2*jumps z)
def stepsCost (δ : ℝ) (z : ℕ) := (4*δ^2)^(2*jumps z)
def ratio (J z : ℕ) := (2:ℝ)^(z^10/J+z^10/J)

structure Adjusted (a r δ D : ℝ) (M J z : ℕ) : Prop where
  high : 2 ≤ z
  gap : 0 < r
  rate : 2*r ≤ a
  scale : 3^16 ≤ M
  large : 3 ≤ J
  depth : (J*3)^16 ≤ z^6
  rare : 4*((z^7:ℕ):ℝ) ≤ r^2*((spanN z:ℝ)*(spanN z:ℝ))
  price : fee a (localCost δ z) (z^10) ≤ (2:ℝ)^(z^9)
  floor : 0 < D
  limit : ratio J z*D < 1

theorem ratio_ge (J z : ℕ) : 1 ≤ ratio J z := one_le_pow₀ (by norm_num)

theorem Adjusted.width (h : Adjusted a r δ D M J z) :
    4*z^7 < spanN z ∧ 2*z^7 < spanN z*spanN z := by
  have hz : 0 < z := by have := h.high; omega
  have he := (Nat.pow_le_pow_left h.high 3).trans (Nat.pow_le_pow_right hz (show 3 ≤ 43 by decide))
  have hs : 4*z^7 < spanN z := by
    unfold spanN
    rw [show (50:ℕ)=43+7 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact ⟨hs,lt_of_lt_of_le (by omega : 2*z^7 < spanN z)
    (Nat.le_mul_of_pos_right _ (by unfold spanN; positivity))⟩

theorem Adjusted.pos (h : Adjusted a r δ D M J z) : 0 < a :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.gap) h.rate

theorem Adjusted.cap (h : Adjusted a r δ D M J z) : D ≤ 1 :=
  (le_mul_of_one_le_left h.floor.le (ratio_ge J z)).trans h.limit.le

theorem Board.join (hp : Board V T (sideN z) (spanN z) (fineN z))
    (h : Scene ψ j T D (localCost δ z) (jumps z) σ) (ha : Adjusted a r δ D M J z)
    (hx : Tile.Grid (sideN z) x) (hy : Tile.Grid (sideN z) y)
    (hi : Tile.Grid (spanN z) i) (hl : Tile.Grid (spanN z) l) (hj : j ∈ V (x,i)) (he : y₀ ∈ V (y,l))
    (hw : Stage V ψ a r (sideN z) (spanN z) (z^7) (z^10) (z^6) x y σ)
    (hs : levels V ψ a r (sideN z) (spanN z) (z^10) M J σ) :
    Reaches ψ (ratio J z) (arcs (jumps z) T) (legs z) j y₀ σ := by
  have hz : 0 < z := by have := ha.high; omega
  have hJ : 0 < J := by have := ha.large; omega
  refine hp.follow h ha.pos ha.width.1 ha.width.2 (by positivity)
    (Nat.pow_le_pow_right hz (by decide)) hx hy hi hl hj he (ratio_ge J z) ha.limit hw ?_
  intro R hr ht
  exact dyadic (fun _ => value_pos ha.floor.le) ha.scale hJ hz ha.depth
    ((Spread.one ht).mono (fun _ => value_pos ha.floor.le) ha.price)
    (hp.toPlot.amplify h ha.pos (by positivity) hr ha.width.2 ha.rare le_rfl ha.price hs)

end XY.Square.Weave
