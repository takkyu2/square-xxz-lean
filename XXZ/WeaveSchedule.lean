module

public import XXZ.WeaveRoom

/-!
# One event for all chosen positions and all dyadic scales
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

def caliber (M J : ℕ) := M*J+57

def Tests (ψ : Wave (Site L)) (a r : ℝ) (M J z : ℕ) :=
  ∀ u, z ≤ u → u ≤ z*2^(z^10) → Sample ψ a r u (u^(caliber M J+1))

theorem Tests.at_level (ht : Tests ψ a r M J z) (e : ℕ) (he : e ≤ z^10) :
    Sample ψ a r (z*2^((e/M)/J)) ((z*2^((e/M)/J))^(caliber M J+1)) :=
  ht _ (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans he))))

theorem Board.big (hp : Board V T N (z^50) (z^8)) (hN : 2^(z^10) ≤ N)
    (hM : 0 < M) (hJ : 3 ≤ J) (hz : 2 ≤ z) (ht : Tests ψ a r M J z)
    (hr : 0 < r) (ha : 2*r ≤ a) :
    Sure ψ (riskBig a r N (z^10)) (levels V ψ a r N (z^50) (z^10) M J) := by
  apply all_levels
  intro e he x hx y hy h
  have hd := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self e M)
  have hu := (hd.trans (Nat.pow_le_pow_right (by decide) he)).trans hN
  have hz' : 0 < z := by omega
  exact hp.one (ht.at_level e he) hr ha (by positivity) (mem_grid.mp hx) (mem_grid.mp hy) h
    hu hd (board_size hz hJ _) (window hz hM (by omega) _)

theorem Board.base (hp : Board V T N (z^50) (z^8)) (hz : 2 ≤ z) (ht : Tests ψ a r M J z)
    (hx : Tile.Grid N x) (hy : Tile.Grid N y) :
    Sure ψ (risk a r N (z^50) (z^7) (z^10) (z^6))
      (Stage V ψ a r N (z^50) (z^7) (z^10) (z^6) x y) := by
  have hz' : 0 < z := by omega
  have hs := ht z le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
  apply hp.toPlot.stage hs (by positivity) (by positivity) hx hy
  · rw [← pow_add,← pow_add]
    exact sample_size hz (by decide) (by decide)
  · rw [← pow_add]
    exact sample_size hz (by decide) (by decide)
  intro i hi
  apply (hp.small hi).inc
  rw [← pow_add]
  exact Nat.pow_le_pow_right hz' (by unfold caliber; omega)

end XY.Square.Weave
