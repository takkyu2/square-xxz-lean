module

public import XXZ.PassTrial

/-!
# From translation symmetry of the resolvent trial to pointwise bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder
open XY.Square.Tile

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}

def shift (x : Site L) := actConfig (Equiv.addLeft x)

theorem shift_apply (x : Site L) (σ) (y) : shift x σ y = σ (x+y) := rfl

theorem shift_step (x : Site L) (k : Bool) (σ) :
    stepAt (0,k) (shift x σ) = shift x (stepAt (x,k) σ) := by
  funext y
  simp only [stepAt,tip,SwapTail.turn_apply,Function.comp_apply,zero_add,shift_apply]
  by_cases h : y = 0
  · subst y; simp
  by_cases g : y = project L (step k)
  · subst y; simp
  rw [Equiv.swap_apply_of_ne_of_ne h g,Equiv.swap_apply_of_ne_of_ne
    (by simpa using h : x+y ≠ x) (by simpa using g : x+y ≠ x+project L (step k))]

omit [Fintype X] in
theorem toggle_away {x y : X} (h : y ≠ x) (σ) : toggle x σ y = σ y :=
  Function.update_of_ne h _ _

theorem shift_flip (x : Site L) (σ) :
    flipPerm 0 (shift x σ) = shift x (flipPerm x σ) := by
  funext y
  rw [shift_apply]
  change toggle 0 (shift x σ) y = toggle x σ (x+y)
  by_cases h : y = 0
  · subst y; simp [toggle,shift_apply]
  rw [toggle_away h,
    toggle_away (by simpa using h : x+y ≠ x),shift_apply]

theorem strain_shift (hi : UniformWave ψ) (hv : invariant g) (x : Site L) (k : Bool) :
    strain ψ g (0,k) = strain ψ g (x,k) := by
  have hp (σ) : ψ (shift x σ) = ψ σ := congrFun (hi x) σ
  have hq (σ) : g (shift x σ) = g σ := hv x σ
  rw [strain,strain,← Equiv.sum_comp (shift x)]
  apply sum_congr rfl
  intro σ _
  rw [shift_step,hp,hp,hq,hq]
  simp only [drive,XY.bit,tip,shift_apply,zero_add,add_zero]
  rfl

theorem debit_shift (hi : UniformWave ψ) (hv : invariant g) (x : Site L) :
    debit ψ g (flipPerm 0) = debit ψ g (flipPerm x) := by
  have hp (σ) : ψ (shift x σ) = ψ σ := congrFun (hi x) σ
  have hq (σ) : g (shift x σ) = g σ := hv x σ
  rw [debit,debit,← Equiv.sum_comp (shift x)]
  apply sum_congr rfl
  intro σ _
  rw [shift_flip,hp,hp,hq,hq]

theorem average (hi : UniformWave ψ) (hv : invariant g) (t h : ℝ) :
    fee t h ψ g / volume L =
      t*(strain ψ g (0,true) + strain ψ g (0,false)) + h*debit ψ g (flipPerm 0) := by
  rw [fee,Fintype.sum_prod_type,div_eq_iff (volume_pos _).ne']
  have h₁ : ∀ x : Site L, ∀ k : Bool, strain ψ g (x,k) = strain ψ g (0,k) :=
    fun x k => (strain_shift hi hv x k).symm
  have h₂ : ∀ x : Site L, debit ψ g (flipPerm x) = debit ψ g (flipPerm 0) :=
    fun x => (debit_shift hi hv x).symm
  simp only [Fintype.sum_bool,h₁,h₂,sum_const,card_univ,nsmul_eq_mul,volume]
  ring

end XY.Square.Pass
