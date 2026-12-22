module

public import XXZ.RippleSlice

/-!
# Complex linearity in the relative profile of the outer current
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Matrix Expansion Rill Jet
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}

theorem slice_add (c : Weights) (r s : Cell → ℂ) (f : State) :
    slice c (r+s) f = slice c r f + slice c s f := by
  funext w
  induction w generalizing f with
  | nil => simp [slice]
  | cons z w ih =>
    simp only [Pi.add_apply,slice,subunit,add_mul,sum_add_distrib,mul_add,ih]
    abel

theorem slice_mul (c : Weights) (r : Cell → ℂ) (f : State) (a : ℂ) :
    slice c (a • r) f = a • slice c r f := by
  funext w
  induction w generalizing f with
  | nil => simp [slice]
  | cons z w ih =>
    simp only [Pi.smul_apply,smul_eq_mul,slice,subunit,ih,mul_add]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [mul_left_comm a]; arg 2; rw [Finset.mul_sum]
    simp only [mul_assoc]

theorem layer_add (c : Weights) (f g : State) : Expansion.layer c (f+g) = Expansion.layer c f + Expansion.layer c g := by
  funext w
  induction w generalizing f g with
  | nil => simp [Expansion.layer]
  | cons z w ih =>
    have he (x : Cell × Bool) : (fun v => (f+g) (x::v)) =
        (fun v => f (x::v)) + (fun v => g (x::v)) := rfl
    rw [Pi.add_apply,Expansion.layer,he,ih]
    simp only [Pi.add_apply,Expansion.layer,Expansion.single,add_sub_add_comm,sum_add_distrib,mul_add]
    abel

theorem layer_mul (c : Weights) (f : State) (a : ℂ) : Expansion.layer c (a • f) = a • Expansion.layer c f := by
  funext w
  induction w generalizing f with
  | nil => simp [Expansion.layer]
  | cons z w ih =>
    have he (x : Cell × Bool) : (fun v => (a • f) (x::v)) = a • (fun v => f (x::v)) := rfl
    rw [Pi.smul_apply,Expansion.layer,he,ih]
    simp only [Pi.smul_apply,smul_eq_mul,Expansion.layer,Expansion.single,mul_add,← mul_sub,← mul_sum]
    rw [Finset.mul_sum]
    exact congrArg (· + _) (sum_congr rfl fun i _ => mul_left_comm ..)

def entryMap (c d : Weights) (n : ℕ) (f : State) : (Cell → ℂ) →ₗ[ℂ] ℂ where
  toFun := entry c d n f
  map_add' r s := by
    have he (a b : State) : (Expansion.layer c)^[n] (a+b) = (Expansion.layer c)^[n] a + (Expansion.layer c)^[n] b := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,layer_add]
    simp only [entry,slice_add,he,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a r := by
    have he (b : State) : (Expansion.layer c)^[n] (a • b) = a • (Expansion.layer c)^[n] b := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,layer_mul]
    simp only [entry,slice_mul,he,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..

end XY.Square.Ripple
