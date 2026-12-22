module

public import XXZ.ColorForm

/-!
# Box symmetries preserving the Hamiltonian and its ground vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

def Rigid (f : Cell → Cell) := ∀ w : World, ∃ e g, Lift w f e g ∧ Network.Sym e

variable {f k : Cell → Cell}

theorem Rigid.comp (a : Rigid f) (b : Rigid k) : Rigid (f ∘ k) := by
  intro w
  obtain ⟨e,g,h,u⟩ := a w
  obtain ⟨s,r,t,v⟩ := b w
  refine ⟨s.trans e,g*r,⟨?_,?_,?_,?_⟩,?_⟩
  · change move e (move s w.ψ) = _
    rw [t.fixed,h.fixed]
  · intro x
    rw [Equiv.trans_apply,t.image,h.image]
    rfl
  · rw [mul_mul_mul_comm,h.unit,t.unit,one_mul]
  · intro x
    rw [Function.comp_apply,h.gauge,t.gauge,mul_assoc]
  intro a b c z
  change _ *ᵥ move e (move s z) = move e (move s (_ *ᵥ z))
  rw [u a b c,v a b c]

theorem rigid_diag : Rigid diag :=
  fun w => ⟨_,1,⟨w.hg.axes w.ht,fun x => rfl,one_mul _,
    fun x => by rw [one_mul,diag_sign]⟩,Network.exchange_sym _⟩

theorem rigid_vertical : Rigid flipY := by
  intro w
  refine ⟨Network.reflect _,1,⟨w.hg.involution w.ht _ ?_ ?_,fun x => ?_,
    one_mul _,fun x => by rw [one_mul,flipY_sign]⟩,Network.reflect_sym _⟩
  · intro i
    simp [Network.reflect_point]
  · exact congrArg Complex.re ((Network.reflect_sym _ _ _ _).expectation _)
  · simp [Network.reflect_point,point,project,flipY]

theorem rigid_horizontal : Rigid flipX :=
  rigid_diag.comp (rigid_vertical.comp rigid_diag)

theorem rigid_shift (z) : Rigid (plus z) := fun w =>
  ⟨Equiv.addLeft (point w z),stagger z,⟨w.hg.invariant w.ht _,
    fun x => (project_add w.L z x).symm,stagger_unit z,stagger_add z⟩,Network.shift_sym _⟩

theorem rigid_wall : Rigid wall := by
  rw [show wall = plus (-1,0) ∘ flipX by funext x; ext <;> simp [wall,plus,flipX,sub_eq_add_neg]]
  exact (rigid_shift _).comp rigid_horizontal

end XY.Square.Dots.SpinForm
