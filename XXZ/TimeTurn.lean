module

public import XXZ.TimeGate

/-!
# Differentiation of rotations on the full two-word algebra
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

structure Changes (R : State → State) : Prop where
  cont : Continuous R
  times : ∀ (ω : State) (x : ℂ) u, R (fun v => ω v * x) u = R ω u * x
  deriv : ∀ {F : ℝ → State} {m : State} {s : ℝ},
    (∀ v, HasDerivWithinAt (fun y => F y v) (m v) (Ici 0) s) →
    ∀ v, HasDerivWithinAt (fun y => R (F y) v) (R m v) (Ici 0) s

theorem Changes.comp (hr : Changes R) (hs : Changes S) : Changes (R ∘ S) where
  cont := hr.cont.comp hs.cont
  times ω x u := by
    simp only [Function.comp_apply,show S (fun v => ω v * x) = fun v => S ω v * x from
      funext (hs.times ω x), hr.times]
  deriv h := hr.deriv (hs.deriv h)

theorem spin_changes (a b : ℝ) : Changes (spin a b) where
  cont := by
    apply continuous_pi
    intro w
    induction w with
    | nil => exact continuous_apply []
    | cons p v ih =>
      obtain ⟨i,c⟩ := p
      have hp (u : Word Cell) : Continuous (fun m : State => spin a b (prependWord u m) v) :=
        ih.comp (continuous_pi fun w => continuous_apply (u ++ w))
      simp only [spin]
      exact (((hp _).const_mul _).sub ((hp _).const_mul _)).add
        ((ih.sub ((hp _).const_mul _)).const_mul _)
  times := fun ω z u => spin_times a b z ω u
  deriv := by
    intro F m s h w
    induction w generalizing F m with
    | nil => exact h []
    | cons p w ih =>
      obtain ⟨i,c⟩ := p
      have hp (u) := ih (F := fun x => prependWord u (F x)) (m := prependWord u m)
        (fun v => h (u++v))
      simp only [spin]
      exact (((hp _).const_mul _).sub ((hp _).const_mul _)).add
        (((ih h).sub ((hp _).const_mul _)).const_mul _)

theorem rotate_changes (f : Cell → ℂ) : Changes (rotate f) where
  cont := continuous_pi fun w => (continuous_apply w).const_mul _
  times _ _ _ := (mul_assoc ..).symm
  deriv h w := (h w).const_mul _

theorem action_changes (a b : ℝ) (z : ℂ) : Changes (action a b z) :=
  (rotate_changes _).comp ((rotate_changes _).comp ((spin_changes ..).comp (rotate_changes _)))

abbrev Joint := Word Cell → State

def both (R : State → State) (m : Joint) : Joint :=
  fun u => R (fun w => R (fun p => m p w) u)

variable {m n : Joint}

theorem Changes.both_cont (hr : Changes R) : Continuous (both R) := by
  apply continuous_pi
  intro u
  exact hr.cont.comp (continuous_pi fun v => (continuous_apply u).comp
    (hr.cont.comp (continuous_pi fun w => (continuous_apply v).comp (continuous_apply w))))

theorem Changes.both_deriv (hr : Changes R) (F : ℝ → Joint)
    (h : ∀ u v, HasDerivWithinAt (fun y => F y u v) (m u v) (Ici 0) s) (u v) :
    HasDerivWithinAt (fun y => both R (F y) u v) (both R m u v) (Ici 0) s :=
  hr.deriv (F := fun y w => R (fun p => F y p w) u) (m := fun w => R (fun p => m p w) u)
    (fun w => hr.deriv (F := fun y p => F y p w) (m := fun p => m p w) (fun p => h p w) u) v

theorem Changes.product (hr : Changes R) (ω : State) :
    both R (fun u v => ω u * ω v) = fun u v => R ω u * R ω v := by
  funext u v
  simp only [both,hr.times]
  simp_rw [mul_comm (R ω u)]
  rw [hr.times]

end Time

end XY.Square
