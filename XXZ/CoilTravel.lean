module

public import XXZ.CoilMatch

/-!
# Directed traversal exhausts each turn component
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

theorem film_iff (u : Story L N) (v : Film L N) :
    Crown.Valid (Region.turns u) v ↔ ∀ z, read v z = read v (forward ho u z) := by
  constructor
  · intro hv z
    obtain ⟨⟨i,x⟩,rfl⟩ := (input L N ho).surjective z
    change read v (enter ho i x) = read v (forward ho u (enter ho i x))
    rw [forward_at]
    exact (matched ho _ _ _).mp (hv i) x
  intro hv i
  apply (matched ho _ _ _).mpr
  intro x
  rw [← forward_at]
  exact hv _

theorem loop_step (u : Story L N) (z : Mark L N) :
    loopAt u z = loopAt u (forward ho u z) := by
  exact (nodes _).mpr fun v hv => (film_iff ho u v).mp hv z

theorem loop_steps (u : Story L N) (z : Mark L N) (k : ℕ) :
    loopAt u z = loopAt u ((forward ho u ^ k) z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    exact ih.trans (loop_step ho u _)

theorem propagation {P : Mark L N → Prop} (h : ∀ z, P z → P (forward ho u z))
    (hz : P z) (hr : loopAt u z = loopAt u z') : P z' := by
  have hh (w : Mark L N) (hw : P w) (k : ℕ) : P ((forward ho u ^ k) w) := by
    induction k with
    | zero => exact hw
    | succ k ih =>
      rw [pow_succ']
      exact h _ ih
  have he (w : Mark L N) : P w ↔ P (forward ho u w) := by
    refine ⟨h w,fun hw => ?_⟩
    have hp := orderOf_pos (forward ho u)
    have ha := hh _ hw (orderOf (forward ho u)-1)
    change P (((forward ho u ^ (orderOf (forward ho u)-1))*forward ho u) w) at ha
    rwa [← pow_succ,Nat.sub_add_cancel (by omega),pow_orderOf_eq_one] at ha
  let v : Film L N := fun i x => decide (P (i,x))
  have hv : Crown.Valid (Region.turns u) v :=
    (film_iff ho _ _).mpr fun w => by simp [read,v,he w]
  have hf : read v z = read v z' := (nodes _).mp hr v hv
  simpa [read,v,hz] using hf

end XY.Square.Coil
