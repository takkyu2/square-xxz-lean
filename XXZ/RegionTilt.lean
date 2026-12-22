module

public import XXZ.RegionOut

/-!
# Deterministic bound on the winding weight after averaging the signs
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

variable {n B : ℕ} [NeZero B] {h : ℝ}

theorem all_signs (hp : Fits p n B) (ht : Tempo β N n) (hb : 0 < β) (he : Even B)
    (hn : 4 ≤ p.t.count) (hh : |h| ≤ 1/(B:ℝ)^3) (G : p.Blocks → Component u)
    (f : Component u → Bool) :
    gift h β (paint ho (color u f)) ≤ Real.exp (amount p (pad p (rawSet p u G))) := by
  obtain ⟨v,hv,hc,hs,hq⟩ := reassign ho p u G hn f
  unfold gift
  apply Real.exp_le_exp.mpr
  change β*h*particle (dye ho (color u f 0)) ≤ _
  rw [hq]
  exact charge_test hp ht hb he hc hs hv hh

theorem tilt (hp : Fits p n B) (ht : Tempo β N n) (hb : 0 < β) (he : Even B)
    (hn : 4 ≤ p.t.count) (hh : |h| ≤ 1/(B:ℝ)^3) (G : p.Blocks → Component u) :
    Crown.twist ho (β*h/2) u ≤ Real.exp (amount p (pad p (rawSet p u G))) := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^pieces u by positivity)
  rw [← ink_twist,ink_sum ho]
  have hc := sum_le_sum (s:=univ) fun f _ => all_signs (ho:=ho) hp ht hb he hn hh G f
  simpa [sum_const,card_univ,nsmul_eq_mul,pieces,Nat.card_eq_fintype_card] using hc

end XY.Square.Region
