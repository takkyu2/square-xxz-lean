module

public import XXZ.TideReward

/-!
# A first passage cannot repeat a strand on the torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem return_zero {a : V} (hw : Wide L N n B) (hv : box n (2*B) a)
    (hh : shift z a = z) (hn : 0 < n) (hb : 0 < B) : a = 0 := by
  obtain ⟨ht,hxy⟩ := Prod.mk.inj hh
  obtain ⟨hx,hy⟩ := Prod.mk.inj hxy
  have ht' : |a none| < N := by
    refine (hv none).trans_lt ?_
    have he : n*(2*B)<N := by have := hw.1; have := Nat.mul_pos hn hb; rw [mul_left_comm]; omega
    rw [normBound,rate]; exact_mod_cast he
  have hs (d : Bool) : |a (some d)| < (↑(L+3:ℕ):ℤ) := by
    refine (hv (some d)).trans_lt ?_
    simp only [normBound,rate,Nat.cast_one,one_mul]
    exact_mod_cast (show 2*B < L+3 by have := hw.2; omega)
  funext d
  rcases d with _|(_|_)
  · exact slide_fixed ht ht'
  · exact slide_fixed hx (hs _)
  exact slide_fixed hy (hs _)

variable {l i j : ℕ}

theorem Run.no_return (h : Run n B ho u z l) (hw : Wide L N n B) (hn : 0 < n) (hb : 0 < B)
    (hi : i < j) (hj : j ≤ l) : visit ho u z i ≠ visit ho u z j := by
  intro he
  have ha : shift (visit ho u z i) (drift ho u z j - drift ho u z i) = visit ho u z i := by
    rw [← drift_sub ho u z i j hi.le,shifted,← visit_add,Nat.add_sub_of_le hi.le,he]
  have hd := sub_eq_zero.mp (return_zero hw
    ((h.stay hj).sub (h.stay (hi.le.trans hj))) ha hn hb)
  apply h.prior (i+(l-j)) (by omega)
  rw [drift_add,he,← hd,← drift_add,Nat.add_sub_of_le hj]
  exact h.flee

end XY.Square.Tide
