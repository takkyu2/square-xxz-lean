module

public import XXZ.SwapTrace

/-!
# The Fock ground-state transform without a charge constraint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}

variable {X : Type} [Fintype X] {u : Wave X} {v : Wave (Site L)}

def scale (u : Wave X) (v : Wave X) : Test X := fun σ => (v σ).re / ‖u σ‖

omit [Fintype X] in
theorem scale_eq (hu : ∀ σ, u σ ≠ 0) (w : Wave X) (σ) :
    (w σ).re = scale u w σ * ‖u σ‖ :=
  (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hu σ))).symm

theorem flip_exchange (i : Edge L) : Function.Involutive (stepAt i) := by
  intro σ
  change (σ ∘ Equiv.swap i.1 (tip i)) ∘ Equiv.swap i.1 (tip i) = σ
  funext j
  simp

theorem step_eq {u : Wave (Site L)} {σ} (hz : u σ = 0) (x : Site L) (a : Bool) :
    swapWeight L σ u x a = u (stepAt (x,a) σ) := by
  unfold swapWeight
  dsimp only
  split
  · rename_i h
    rw [stepAt,turn_apply,show σ ∘ Equiv.swap (x,a).1 (tip (x,a)) = σ from
      funext (Equiv.apply_swap_eq_self h),hz]
  rfl

theorem local_form {σ : Config (Site L)} (hz : v σ = 0) :
    ((gapOp t K μ h E L *ᵥ v) σ).re =
      -t * (∑ i : Edge L, (v (stepAt i σ)).re) - h * ∑ i, (v (flipPerm i σ)).re := by
  rw [gapOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
    hz,smul_zero,sub_zero,fieldOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,
    Upper.field_flip,hamiltonian_add,Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,
    diagonal_zero hz,smul_zero,add_zero,hamiltonian_action,hz]
  simp only [ite_self,mul_zero,sub_zero,step_eq hz,smul_eq_mul,Complex.sub_re,Complex.re_sum,
    neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  rw [sum_neg_distrib,← mul_sum,← Fintype.sum_prod_type (fun i : Edge L => (v (stepAt i σ)).re)]
  rfl

theorem transformed (hg : FieldGround t K μ h E L (modulus ψ)) (hp : ∀ σ, ψ σ ≠ 0)
    (v : Wave (Site L)) (σ) :
    ((gapOp t K μ h E L *ᵥ v) σ).re =
      t * (∑ i : Edge L, (scale ψ v σ - scale ψ v (stepAt i σ)) * ‖ψ (stepAt i σ)‖) +
      h * ∑ i, (scale ψ v σ - scale ψ v (flipPerm i σ)) * ‖ψ (flipPerm i σ)‖ := by
  let w := v - (v σ / (‖ψ σ‖ : ℂ)) • modulus ψ
  have hz : w σ = 0 := by
    simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,modulus]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hp σ))),sub_self]
  have he := local_form (t:=t) (K:=K) (μ:=μ) (h:=h) (E:=E) hz
  have hw (τ) : (w τ).re = -((scale ψ v σ - scale ψ v τ) * ‖ψ τ‖) := by
    simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,modulus,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.div_ofReal_re]
    rw [sub_mul,neg_sub,← scale_eq hp]
    rfl
  have hx : gapOp t K μ h E L *ᵥ w = gapOp t K μ h E L *ᵥ v := by
    unfold w
    rw [mulVec_sub,mulVec_smul,hg.zero,smul_zero,sub_zero]
  simp only [hx,hw,sum_neg_distrib,neg_mul,mul_neg,neg_neg,sub_neg_eq_add] at he
  exact he

theorem symmetrize (u : Wave X) (f : Test X) (e : Perm X) (he : Function.Involutive e) :
    2 * (∑ σ, f σ * ‖u σ‖ * ((f σ - f (e σ)) * ‖u (e σ)‖)) = debit u f e := by
  let g := fun σ => f σ * ‖u σ‖ * ((f σ - f (e σ)) * ‖u (e σ)‖)
  change 2 * ∑ σ, g σ = _
  calc
    _ = (∑ σ, g σ) + ∑ σ, g (e σ) := by rw [Equiv.sum_comp e g,two_mul]
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun σ _ => by unfold g; rw [he]; ring

theorem exchange_sum {ι : Type} [Fintype ι] (hp : ∀ σ, u σ ≠ 0) (v : Wave X)
    (D : ι → Perm X) (he : ∀ i, Function.Involutive (D i)) (t : ℝ) :
    2 * (∑ σ, (v σ).re * (t * ∑ i,
      (scale u v σ - scale u v (D i σ)) * ‖u (D i σ)‖)) =
    t * ∑ i, debit u (scale u v) (D i) := by
  simp only [mul_left_comm (Complex.re _) t,← mul_sum]
  rw [mul_left_comm 2 t]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have ht := symmetrize u (scale u v) (D i) (he i)
  simp only [mul_sum,← scale_eq hp] at ht
  exact ht

theorem real_form (hg : FieldGround t K μ h E L (modulus ψ)) (hp : ∀ σ, ψ σ ≠ 0)
    (v : Wave (Site L)) :
    2 * (∑ σ, (v σ).re * ((gapOp t K μ h E L *ᵥ v) σ).re) =
      t * action ψ univ (scale ψ v) + h * ∑ i, debit ψ (scale ψ v) (flipPerm i) := by
  simp only [transformed hg hp,mul_add,sum_add_distrib]
  rw [exchange_sum hp v stepAt flip_exchange t,
    exchange_sum hp v flipPerm (fun i => toggle_twice i) h]
  rfl

theorem real_sum_le (hg : FieldGround t K μ h E L (modulus ψ)) (hp : ∀ σ, ψ σ ≠ 0)
    (hh : 0 ≤ h) (v : Wave (Site L)) :
    t * action ψ univ (scale ψ v) ≤
    2 * (∑ σ, (v σ).re * ((gapOp t K μ h E L *ᵥ v) σ).re) := by
  rw [real_form hg hp]
  exact le_add_of_nonneg_right (mul_nonneg hh (sum_nonneg fun _ _ => debit_pos ..))

theorem action_le (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (v : Wave (Site L)) :
    t * action ψ univ (scale ψ v) ≤ 2*(ev v (gapOp t K μ h E L)).re := by
  have hp := Upper.everywhere ht hh hg
  have he := real_sum_le (hg.modulus ht hh.le) hp hh.le v
  have hi := (mul_nonneg ht (action_pos ..)).trans
    (real_sum_le (hg.modulus ht hh.le) hp hh.le (Complex.I • v))
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,zero_sub,neg_mul_neg] at hi
  simp only [ev,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    neg_mul,sub_neg_eq_add,sum_add_distrib]
  linarith only [he,hi]

theorem separate {ι : Type} (I : Finset ι) (U : ι → Finset (Edge L))
    (hb : ∀ i, ((I.filter fun j => i ∈ U j).card:ℝ) ≤ b) (f : Test (Site L)) :
    ∑ j ∈ I, action ψ (U j) f ≤ b * action ψ univ f := by
  let g (i : Edge L) := debit ψ f (stepAt i)
  have he (j) : action ψ (U j) f = ∑ i, if i ∈ U j then g i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  simp only [he]
  rw [sum_comm,action,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (debit_pos ..)

end XY.Square.SwapTail
