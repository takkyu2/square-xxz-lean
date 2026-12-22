module

public import XXZ.BankField

/-!
# A common polynomial budget for the two mesh scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bank

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def fee (L B : ℕ) (D : ℝ) := 3*volume L+1 + 10^12*(B:ℝ)^2*D

theorem coef {b : ℝ} (hb : 0 < b) (hd : d*b^2 ≤ 4) :
    (48*(1/b)^2 + 64*d)*b^2 ≤ 304 := by
  have he : (1/b)^2*b^2 = 1 := by field_simp
  linear_combination 48*he + 64*hd

theorem fine_fee {D : ℝ} (hD : 0 ≤ D) (hb : 0 < (B:ℝ)) (hd : d*B^2 ≤ 4) :
    Brook.estimate L B (1/B) d (8*B*D) (2*D) ≤ fee L B D := by
  unfold Brook.estimate fee
  linear_combination 8*(B:ℝ)^2*D*coef hb hd + 999999997436*(B:ℝ)^2*(neg_nonpos.mpr hD)

theorem coarse_fee {v D : ℝ} (hv : 0 ≤ v) (hD : 0 ≤ D)
    (hb : 0 < (B:ℝ)) (hd : d*B^2 ≤ 4) (hs : v*B^2 ≤ 1000000000*D) :
    Brook.estimate L (B^2) (1/B) d v (2*v) ≤ fee L B D := by
  unfold Brook.estimate fee
  push_cast
  linear_combination (B:ℝ)^4*v*coef hb hd + 436*(B:ℝ)^2*hs + 564000000000*(B:ℝ)^2*(neg_nonpos.mpr hD)

end XY.Square.Bank
