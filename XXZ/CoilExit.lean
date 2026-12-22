module

public import XXZ.CoilTravel

/-!
# Exit points and the cyclic summation formula
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Coil

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Ridge

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)

theorem reaches (hr : loopAt u z = loopAt u z') :
    ∃ k : ℕ, (forward ho u ^ k) z = z' := by
  refine propagation ho (P:=fun w => ∃ k : ℕ, (forward ho u ^ k) z = w)
    ?_ ⟨0,rfl⟩ hr
  rintro w ⟨k,rfl⟩
  exact ⟨k+1,by rw [pow_succ'];rfl⟩

theorem travel (hr : loopAt u z = loopAt u z') {P : Mark L N → Prop}
    (hz : P z) (h : ∀ w, loopAt u z = loopAt u w → P w → P (forward ho u w)) : P z' := by
  suffices loopAt u z = loopAt u z' ∧ P z' from this.2
  refine propagation ho (P:=fun w => loopAt u z = loopAt u w ∧ P w) ?_ ⟨rfl,hz⟩ hr
  exact fun w hw => ⟨hw.1.trans (loop_step ho u _),h w hw.1 hw.2⟩

theorem exit (hr : loopAt u z = loopAt u z') {P : Mark L N → Prop}
    (hz : P z) (hz' : ¬P z') :
    ∃ w, loopAt u z = loopAt u w ∧ P w ∧ ¬P (forward ho u w) := by
  by_contra! he
  exact hz' (travel ho hr hz he)

theorem sum_next {A : Type} [AddCommMonoid A] (u : Story L N)
    (F : Mark L N → A) :
    ∑ w : Mark L N, F (forward ho u w) = ∑ w : Mark L N, F w :=
  Equiv.sum_comp (forward ho u) F

end XY.Square.Coil
