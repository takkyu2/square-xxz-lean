module

public import XXZ.NearMode
public import XXZ.AdSeries

/-!
# A derivative identity for real-time propagation in the interaction picture
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso NormedSpace
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

def motion (U A : Op X) (s : ℝ) := exp (s • U) * A * exp (s • -U)

@[simp] theorem initial (U A : Op X) : motion U A 0 = A := by simp [motion]

theorem un (ha : Aᴴ = -A) (s : ℝ) : exp (s • A) ∈ unitary (Op X) := by
  have h : star (exp (s • A)) = exp (-(s • A)) := by
    rw [star_eq_conjTranspose,← exp_conjTranspose,conjTranspose_smul,ha,star_trivial,smul_neg]
  exact ⟨by rw [h,Pulse.cancel_neg],by rw [h,Pulse.cancel_exp]⟩

theorem preserved (ha : Aᴴ = -A) (B : Op X) (s : ℝ) :
    ‖motion A B s‖ = ‖B‖ := by
  let U : unitary (Op X) := ⟨_,un ha s⟩
  let V : unitary (Op X) := ⟨_,un (show (-A)ᴴ = - -A by simp [ha]) s⟩
  change ‖(U:Op X) * B * (V:Op X)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem motion_deriv (A B : Op X) (r : ℝ) :
    HasDerivAt (motion A B) (adOp A (motion A B r)) r := by
  have he := ((hasDerivAt_exp_smul_const' A r).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const (-A) r)
  unfold motion adOp
  convert he using 1
  noncomm_ring

theorem interaction_deriv (A B R Z : Op X) (hr : Commute A R) (r : ℝ) :
    HasDerivAt (fun s => motion (-R) (adOp A (motion (R+Z) B s)) s)
      (motion (-R) (adOp A (adOp Z (motion (R+Z) B r))) r) r := by
  have hd := motion_deriv (R+Z) B r
  have he := (hd.const_mul A).sub (hd.mul_const A)
  have hl := ((hasDerivAt_exp_smul_const (-R) r).fun_mul he).fun_mul
    (hasDerivAt_exp_smul_const' R r)
  simp only [motion,adOp,neg_neg,Pi.sub_apply] at *
  convert hl using 1
  simp only [neg_mul,mul_neg,mul_assoc]
  have heq (C : Op X) : A * (R*C) = R*(A*C) := by rw [← mul_assoc,hr.eq,mul_assoc]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_assoc,heq]
  noncomm_ring

theorem transfer {R Z : Op X} (hr : Commute A R) (ha : Commute A B) (hu : Rᴴ = -R)
    (hs : 0 ≤ s) (f : ℝ → ℝ) (hf : 0 ≤ f 0) (g : ℝ → ℝ)
    (hd : ∀ r, HasDerivAt f (g r) r)
    (he : ∀ r, 0 ≤ r → 2 * ‖A‖ * ‖adOp Z (motion (R+Z) B r)‖ ≤ g r) :
    ‖adOp A (motion (R+Z) B s)‖ ≤ f s := by
  let F (r : ℝ) := motion (-R) (adOp A (motion (R+Z) B r)) r
  let G (r : ℝ) := motion (-R) (adOp A (adOp Z (motion (R+Z) B r))) r
  have hx (r) : HasDerivAt F (G r) r := interaction_deriv A B R Z hr r
  have hy : (-R)ᴴ = - -R := by simp [hu]
  rw [← preserved hy _ s]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := F) (f' := G) (a := 0) (b := s)
    (fun x _ => (hx x).continuousAt.continuousWithinAt)
    (fun x _ => (hx x).hasDerivWithinAt)
    (B := f) (by simpa [F,adOp,ha.eq] using hf)
    hd ?_ (Set.right_mem_Icc.mpr hs)
  intro x hx'
  unfold G
  rw [preserved hy]
  exact (comm_norm ..).trans (he x hx'.1)

end XY.Square.Near
