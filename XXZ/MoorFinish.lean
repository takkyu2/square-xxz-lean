module

public import XXZ.MoorRange

/-!
# Reduction to the local recovery of the insertion weights
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable {m e : ℝ}

theorem micro (h : recover) (he : 0 < e) (hu : e ≤ 1) (hm : 100*e < m) :
    Wake.micro m e := by
  obtain ⟨l,hl,hs,hg⟩ := ((eventually_ge_atTop 32).and (grow he)).exists
  obtain ⟨G,hG,y,hy,hc⟩ := h (Wake.radius l 0) hs.wide
  refine ⟨l,hl,hg,y,hy,?_⟩
  filter_upwards [eventually_ge_atTop l] with k hk
  exact fun d hd => base hl hs he hu hm hc hk hd

theorem offers (h : recover) (he : 0 < e) (hu : e ≤ 1) (hm : 100*e < m) :
    Hull.offers m e := Keel.offers he hu (Wake.deals he hu (micro h he hu hm))

end XY.Square.Moor
