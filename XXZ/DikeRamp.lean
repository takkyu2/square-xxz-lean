module

public import XXZ.DikeSmooth

/-!
# A traversal potential for the boundary of any collection of panels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (S : Finset p.Blocks) [NeZero n]

theorem ramp (hp : Sleet.Fits p n (8*r)) (ht : Sleet.Tempo β N n) (ha : 0 ≤ a) :
    Ramp (thick p S ∘ loc p) (label p S ∘ loc p) (field p S n r a) (dt N*β) a (a*r) := by
  refine ⟨dimers hp S a,at_tick S hp ht ha,at_bond S hp ha,?_,?_,?_,?_,?_⟩
  · intro i e hx hy
    exact common p S hx hy
  · intro i x hx
    have h := Dike.lift S hp (i:=i) (x:=x) a ((high p S).mpr hx)
    exact h.1.trans h.2.symm
  · intro i e hx _
    exact flat S hp (j:=i) (.inr (.inl rfl)) (.inl rfl) a ((high p S).mpr hx)
  · intro i e he
    exact ⟨Dike.same S hp (.inr (.inl rfl)) a he,Dike.same S hp (.inl rfl) a he⟩
  exact fun i x b h => Dike.lift S hp a h

end XY.Square.Dike
