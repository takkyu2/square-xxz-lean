module

public import XXZ.BuoyMean

/-!
# The loss incurred in taking a single separated class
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

variable [NeZero H] [NeZero z]

theorem ratio (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B) (h : p.t.width=z*H)
    (f : p.Blocks → Hue) (ha : 0 < a) (c : ℝ) (u : Story L N) (P : Mark L N → Prop) :
    shrink B z a*M.d*(∑ v, Moor.charge h M B c u P v) ≤
      uniform (fun k => a*M.d*(allot h M c u P f k).card) := by
  let count := Fintype.card (Hue × Fin z)
  have hi : (0:ℝ) < count := by unfold count;positivity
  have hd := M.scene.hd
  have hb' : 0 < B := by omega
  have hs : ∑ v, Moor.charge h M B c u P v ≤
      2*(B:ℝ)^3*∑ k, ((allot h M c u P f k).card:ℝ) := by
    by_cases hl : light M.mesh c u
    · refine (Moor.total hp hb h c u P).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact_mod_cast (wide (h:=h) (P:=P) f hl)
    rw [dark hl]; positivity
  rw [uniform,← Finset.mul_sum,shrink]
  change a/((count:ℝ)*(2*B^3))*_ * _ ≤ _ / (count:ℝ)
  field_simp
  linarith only [hs]

end XY.Square.Buoy
