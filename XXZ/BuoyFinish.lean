module

public import XXZ.BuoyDeal

/-!
# Sufficiency of a decoder with a uniform lower weight per insertion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

theorem single [NeZero H] [NeZero z] (h₁ : deal h M a c)
    (ha : 0 < a) (hb : a ≤ 1) (hd : M.d ≤ 1) : Single h M (a/2) c := by
  intro S hs w E I T Y he hy
  obtain ⟨R,hR⟩ := h₁ S hs w I
  rw [← settle M R Y,Fintype.sum_prod_type]
  refine sum_le_sum fun u _ => ?_
  by_cases hu : E u
  · rw [ite_eq_left hu]
    exact row hR (he u hu) (hy u hu) ha hb hd
  rw [ite_eq_right hu]
  exact sum_nonneg fun _ _ => nonneg ..

def terms (B G : ℕ) [NeZero B] [NeZero G] (a : ℝ) :=
  ∀ {L N : ℕ} [NeZero N] {M : Board L N} {D : ℕ} [NeZero D]
    (k : Bench M B G D) {p : Layout L N} (hp : Sleet.Fits p M.n B)
    {j : ℕ} (_ : Reef.Tower j p M.p),
    deal (k.frame hp) M a (Moor.room B G)

theorem cash [NeZero B] [NeZero G] (ht : terms B G a) (ha : 0 < a) (hb : a ≤ 1) :
    Moor.cash B G (shrink B (B^16*B) (a/2)) := by
  intro L N _ M D _ k p hp j t
  exact rebate hp ((by decide : 2 ≤ 64).trans k.size.wide) (by positivity)
    (single (ht k hp t) ha hb k.axis)

end XY.Square.Buoy
