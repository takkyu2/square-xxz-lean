module

public import XXZ.BankArea

/-!
# Endpoint bounds for tilted charges and coarse passages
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

variable {D : ℝ} {A : q.Blocks → Prop} {f : p.Blocks → Bool} {g : q.Blocks → Bool}
  {s : Tower k p q} {S : Finset q.Blocks}

def rim (q : Layout L N) (A : q.Blocks → Prop) (g : q.Blocks → Bool) :=
  (halo q (Reef.border q A g) 3).filter A

theorem rim_cost (h : Scene p q ho n B k d β) (hg : Approx s A f g)
    (hD : (Reef.area p (A ∘ s.up) f:ℝ) ≤ D) (y : q.Blocks → Bool) :
    Meets L N d β (fee L B D) (fun u => (1/(B:ℝ))/2 *
      Brook.full ho u (dt N*β) (mask (p:=q) (rim q A g) y ∘ loc q)) := by
  have hd := (Nat.cast_nonneg _).trans hD
  refine coarse_cost h hd ?_ y
  have hf : (↑(rim q A g).card:ℝ) ≤ (halo q (Reef.border q A g) 3).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset ..))
  exact (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans <|
    (border_area h hg hD 3).trans (mul_le_mul_of_nonneg_right (by norm_num) hd)

def offers (q : Layout L N) (A : q.Blocks → Prop) (g : q.Blocks → Bool) (u : Story L N) :=
  Dike.long q (Dike.around q (Reef.border q A g)) u

theorem offers_cost [NeZero n] (h : Scene p q ho n B k d β) (hg : Approx s A f g)
    (hD : (Reef.area p (A ∘ s.up) f:ℝ) ≤ D) {r : ℕ} (hr : B^2=8*r) :
    Meets L N d β (fee L B D) (fun u =>
      B/(2:ℝ)^30 * (offers q A g u).card) := by
  have hd := (Nat.cast_nonneg _).trans hD
  exact long_cost h hr hd ((border_area h hg hD 1).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hd))

end XY.Square.Bank
