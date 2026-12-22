module

public import XXZ.PassQuiet
public import XXZ.Optical

/-!
# Expansion of the tilted Fock form on the full configuration space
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

def static (ψ : Wave (Site L)) (i : Edge L) :=
  ∑ σ, ‖ψ σ‖ * ‖ψ (stepAt i σ)‖ * (drive i σ)^2

def force (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) (i : Edge L) :=
  ∑ σ, ‖ψ σ‖ * ‖ψ (stepAt i σ)‖ * g σ * drive i σ

def fee (t h : ℝ) (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) :=
  t * ∑ i, strain ψ g i + h * ∑ x, debit ψ g (flipPerm x)

theorem reverse_drive (i : Edge L) (σ) : drive i (stepAt i σ) = -drive i σ := by
  simp only [drive,XY.bit,stepAt,SwapTail.turn_apply,Function.comp_apply,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  split <;> ring

theorem expand (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) (i : Edge L) :
    strain ψ g i = static ψ i + 4*force ψ g i + debit ψ g (stepAt i) := by
  let f := fun σ => ‖ψ σ‖ * ‖ψ (stepAt i σ)‖ * g σ * drive i σ
  have hf : 4*force ψ g i = 2 * (∑ σ, f σ) + 2 * ∑ σ, f (stepAt i σ) := by
    rw [Equiv.sum_comp (stepAt i) f]; unfold force f; ring
  rw [hf,strain,static,debit,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by unfold f; rw [flip_exchange,reverse_drive]; ring

theorem expand_all (t h : ℝ) (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) :
    fee t h ψ g =
      t * (∑ x, static ψ (x,false)) + 4*(t*∑ x, force ψ g (x,false)) +
        (t * action ψ univ g + h * ∑ i, debit ψ g (flipPerm i)) := by
  have h₁ (x : Site L) : static ψ (x,true) = 0 := by simp [static,drive]
  have h₂ (x : Site L) : force ψ g (x,true) = 0 := by simp [force,drive]
  simp only [fee,expand,sum_add_distrib,← mul_sum,action,Fintype.sum_prod_type,
    Fintype.sum_bool,h₁,h₂,zero_add]
  ring

theorem kinetic (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (v : Wave (Site L)) :
    t * action ψ univ (scale ψ (Complex.I • v)) +
      h * ∑ i, debit ψ (scale ψ (Complex.I • v)) (flipPerm i) ≤
        2*(ev v (gapOp t K μ h E L)).re := by
  have hp := Upper.everywhere ht hh hg
  have he := (mul_nonneg ht (action_pos ..)).trans (real_sum_le (hg.modulus ht hh.le) hp hh.le v)
  rw [← real_form (hg.modulus ht hh.le) hp]
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,zero_sub,mul_neg,neg_neg,ev,Complex.re_sum,Complex.conj_re,
    Complex.conj_im,neg_mul,sub_neg_eq_add,sum_add_distrib]
  linarith only [he]

end XY.Square.Pass
