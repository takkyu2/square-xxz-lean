module

public import XXZ.WickFinish

/-!
# Uniform linear lower bound from the isotropic order estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



theorem linear (hp : 81/10000 ≤ M (1/2) (2*(1/2)) (4*(1/2))^2/4) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ t K : ℝ, 0 < t → 1 < XY.Square.delta t K → XY.Square.delta t K < 1+ε →
        c*(XY.Square.delta t K-1) ≤ XY.Square.width t K / XY.Square.J t := by
  have hm : 0 < M (1/2) (2*(1/2)) (2*(2*(1/2))) := by
    norm_num at hp ⊢
    by_contra! hh
    have he := le_antisymm hh (M_nonneg ..)
    rw [he] at hp
    norm_num at hp
  have hb := Cusp.base_iso (by norm_num : (0:ℝ) < 1/2) hm
  norm_num at hb
  refine Hull.linear hb (fun e he hu => Spool.offers he ?_ hu)
  linarith [hb.high]

end XY.Square.Spool
