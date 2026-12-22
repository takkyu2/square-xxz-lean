module

public import XXZ.FaintAction

/-!
# Insertion phases at two vacant sites share a common background
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def mismatch (v : Wave X) (x : X) (A : Op X) :=
  ∑ σ, ‖((ladder x false *ᵥ modulus v) σ) * (A *ᵥ v) σ -
    (A *ᵥ modulus v) σ * (ladder x false *ᵥ v) σ‖

theorem mismatch_nn (v : Wave X) (x : X) (A : Op X) : 0 ≤ mismatch v x A :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem ladder_act [DecidableEq X] (v : Wave X) (x : X) (σ : Config X) :
    (ladder x false *ᵥ v) σ = if σ x = false then v (toggle x σ) else 0 := by
  rw [ladder_action_dec]
  split
  · rename_i h
    simp [toggle,h]
    congr!
  rfl

theorem mismatch_single [DecidableEq X] (v : Wave X) (x y : X) :
    mismatch v x (ladder y false) ≤ error v x y := by
  let T := Diag.flip x y
  let f σ := ‖(‖v (T σ)‖:ℂ)*v σ - (‖v σ‖:ℂ)*v (T σ)‖
  change _ ≤ ∑ σ, f σ
  rw [← Equiv.sum_comp (flipPerm x) f]
  refine sum_le_sum fun σ _ => ?_
  simp only [ladder_act]
  split
  · rename_i hx
    split
    · rename_i hy
      unfold f T
      change _ ≤ ‖(‖v (Diag.flip x y (toggle x σ))‖:ℂ)*v (toggle x σ) -
        (‖v (toggle x σ)‖:ℂ)*v (Diag.flip x y (toggle x σ))‖
      rw [toggle_flip _ _ _ (hx.trans hy.symm),norm_sub_rev]
      exact le_rfl
    simp [f]
  simp [f]

theorem mismatch_avg (v : Wave (Site L)) (x : Site L) (R : ℕ) :
    mismatch v x (wide L R false) ≤ (volume R)⁻¹ *
      ∑ y : Site R, error v x (windowMap L R y) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mismatch_single v x (windowMap L R y)) (inv_nonneg.mpr (volume_pos R).le))
  simp only [mismatch,wide,collective,smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply]
  rw [sum_comm (s:=univ (α:=Site R)),mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm _ (((volume R)⁻¹:ℝ):ℂ),mul_assoc (((volume R)⁻¹:ℝ):ℂ),← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos R)),
    mul_sum,sum_mul,← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr (volume_pos R).le)

theorem Soft.matching (h : Soft l α) (hu : ∀ᶠ i in F, mass (α i) = 1) (ht : 0 < p.1)
    (x : Cell) :
    Tendsto (fun i => mismatch (α i.2) (l.loc x i.2) (l.mean i)) (rounds F) (𝓝 0) := by
  apply Tendsto.curry (f:=fun R i => mismatch (α i) (l.loc x i) (wide (l.L i) R false))
  refine Eventually.of_forall fun R => squeeze_zero (fun _ => mismatch_nn ..)
    (fun i => mismatch_avg (α i) (l.loc x i) R) ?_
  have he := (tendsto_finsetSum univ fun y _ => h.unit_error hu ht x (liftSite R y)).const_mul
    (volume R)⁻¹
  rw [sum_const_zero,mul_zero] at he
  exact he

end XY.Square.Faint
