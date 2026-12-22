module

public import XXZ.BankCoarse

/-!
# Exponential test for distinct long loops with scale proportional coefficient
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

theorem long_cost [NeZero n] (h : Scene p q ho n B k d β) {r : ℕ} (hr : B^2=8*r)
    (hD : 0 ≤ D) (hS : (S.card:ℝ)*B^2 ≤ 10000000*D) :
    Meets L N d β (fee L B D) (fun u =>
      B/(2:ℝ)^30 * (Dike.long q S u).card) := by
  have hs : 0 < (B:ℝ) := by exact_mod_cast h.pos
  have hx : (B:ℝ)^2=8*r := by exact_mod_cast hr
  have he : ∀ x : ℝ, (B:ℝ)/(2:ℝ)^30*x = 2*(1/(B:ℝ)*r)*(x*(1/(2:ℝ)^28)) := by
    intro x
    field_simp
    linear_combination x*hx
  simp_rw [he]
  have hq := h.coarse
  rw [hr] at hq
  refine Sleet.Cost.raise (Dike.long_test S h.sound hq h.ht h.hb h.hd (by positivity)
    (le_refl _)) (Crown.moment_pos ..).le ?_
  rw [Dike.allowance,← hr,show 54*(S.card:ℝ) = 2*(27*S.card) by ring]
  refine coarse_fee (by positivity) hD hs h.shell ?_
  linear_combination 27*hS + 730000000*(neg_nonpos.mpr hD)

end XY.Square.Bank
