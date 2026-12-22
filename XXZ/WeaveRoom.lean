module

public import XXZ.WeaveBoard

/-!
# Polynomial diameters and the quadratic size condition on every level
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

theorem window (hz : 2 ≤ z) (hM : 0 < M) (hJ : 0 < J) (e : ℕ) :
    2*2^e*z^50*z^8 ≤ (z*2^((e/M)/J))^(M*J+57+1) := by
  let d := (e/M)/J
  have hd : e+1 ≤ (d+1)*(M*J) := by
    rw [show d = e/(M*J) from Nat.div_div_eq_div_mul e M J]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hM hJ)).mp (Nat.lt_succ_self _)
  have he : 2*2^e ≤ (z*2^d)^(M*J) := by
    rw [← pow_succ']
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans
    rw [pow_mul,pow_succ']
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hz) _
  have hu := Nat.le_mul_of_pos_right z (show 0 < 2^d by positivity)
  change _ ≤ (z*2^d)^(M*J+57+1)
  rw [Nat.add_assoc,pow_add _ (M*J),Nat.mul_assoc (2*2^e),← pow_add]
  exact Nat.mul_le_mul he (Nat.pow_le_pow_left hu _)

theorem board_size (hz : 2 ≤ z) (hJ : 3 ≤ J) (d : ℕ) :
    z*2^(d/J)*(z^10*2^(d/J)+4)^2 ≤ 2^d*(z^50*z^50)*(z^8*z^8) := by
  have hz' : 0 < z := by omega
  have hd := (Nat.mul_le_mul_right (d/J) hJ).trans (Nat.mul_div_le d J)
  have he : 4 ≤ z^10*2^(d/J) := by
    have h := Nat.pow_le_pow_left hz 10
    exact (show 4 ≤ z^10 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hu : z^10*2^(d/J)+4 ≤ z^11*2^(d/J) := by
    rw [show z^11 = z*z^10 by ring,Nat.mul_assoc]
    exact (show _ ≤ 2*(z^10*2^(d/J)) by omega).trans (Nat.mul_le_mul_right _ hz)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans
  rw [show z*2^(d/J)*(z^11*2^(d/J))^2 = 2^(3*(d/J))*z^23 by
    rw [Nat.mul_comm 3,pow_mul]; ring]
  rw [Nat.mul_assoc (2^d),show z^50*z^50*(z^8*z^8) = z^116 by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (Nat.pow_le_pow_right hz' (by decide))

theorem sample_size {l j : ℕ} (hz : 2 ≤ z) (hl : 2 ≤ l) (hj : 1+2*(l+1) ≤ j) :
    z*(z^l+4)^2 ≤ z^j := by
  have he := (Nat.pow_le_pow_left hz 2).trans (Nat.pow_le_pow_right (by omega : 0 < z) hl)
  have hu : z^l+4 ≤ z^(l+1) := by
    rw [pow_succ']
    exact (show _ ≤ 2*z^l by omega).trans (Nat.mul_le_mul_right _ hz)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans
  rw [← pow_mul,Nat.mul_comm _ 2,← pow_succ',Nat.add_comm]
  exact Nat.pow_le_pow_right (by omega) hj

end XY.Square.Weave
