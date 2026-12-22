module

public import XXZ.NearShell

/-!
# A real-time light-cone estimate on every finite torus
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

def speed (t K μ : ℝ) := 64*magnitude t K μ

theorem velocity (t K μ : ℝ) : 0 < speed t K μ := mul_pos (by norm_num) (positive ..)

theorem spin_support (i : X) : Touched i i (W i) :=
  fun _ hi _ => ((hi false).sub_right (hi true)).smul_right Complex.I

theorem propagate (hh : |h| ≤ 1) (t K μ E : ℝ) (y : Site L) (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    {i j : Site L} {A : Op (Site L)} (ha : Touched i j A) (hi : Far y n i) (hj : Far y n j) :
    ‖adOp A (motion (generator t K μ h E L) (W y) s)‖ ≤
      2 * ‖A‖ * Real.exp (speed t K μ*s-n) := by
  induction n generalizing i j A s with
  | zero =>
    apply (comm_norm ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [preserved (gen_adj ..),Nat.cast_zero,sub_zero]
    exact (w_le _).trans (Real.one_le_exp_iff.mpr (mul_nonneg (velocity ..).le hs))
  | succ n ih =>
    let Z := shell t K μ h i j
    let U := generator t K μ h E L
    let R := U-Z
    let v := speed t K μ
    have he : R+Z = U := sub_add_cancel _ _
    have hr : Rᴴ = -R := by
      simp only [R,U,Z,conjTranspose_sub,gen_adj,shell_adj,neg_sub]
      abel
    have hc : Commute A (W y) :=
      (ha (W y) (fun b => (yl hi.ne.symm b).smul_left Complex.I)
        (fun b => (yl hj.ne.symm b).smul_left Complex.I)).symm
    have hd (r : ℝ) :
        HasDerivAt (fun s => 2*‖A‖*Real.exp (v*s-↑(n+1:ℕ)))
          (2*‖A‖*(Real.exp (v*r-↑(n+1:ℕ))*v)) r := by
      simpa using ((((hasDerivAt_id' r).const_mul v).sub_const (↑(n+1:ℕ) : ℝ)).exp.const_mul
        (2*‖A‖))
    change ‖adOp A (motion U (W y) s)‖ ≤ _
    rw [← he]
    refine transfer (outside_commute ha t K μ h E) hc hr hs _ (by positivity) _ hd ?_
    intro r hr'
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let c := magnitude t K μ
    have hp : 0 < c := positive ..
    have h1 (a : Edge L) (ha' : a ∈ touching i j) :
        ‖adOp (unitEdge t K μ h a) (motion U (W y) r)‖ ≤ 2*c*Real.exp (v*r-n) := by
      have hf : Far y n a.1 ∧ Far y n (dst a) := by
        rcases mem_union.mp ha' with hl|hl
        · exact inside hi a hl
        · exact inside hj a hl
      have ht : Touched a.1 (dst a) (unitEdge t K μ h a) :=
        fun B hx hy => (term_local t K μ h _ _ B hx hy).smul_right Complex.I
      apply (ih r hr' ht hf.1 hf.2).trans
      have hz : ‖unitEdge t K μ h a‖ ≤ c := by
        rw [unitEdge,norm_smul,Complex.norm_I,one_mul]
        exact term_le hh t K μ _ _
      gcongr
    rw [show Z = ∑ a ∈ touching i j, unitEdge t K μ h a from rfl,sum_ad]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum h1).trans
    rw [sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have ht : ((touching i j).card : ℝ) ≤ 8 := by exact_mod_cast count i j
    have hu : Real.exp (v*r-n) ≤ Real.exp (v*r-(n+1))*4 := by
      rw [show v*r-n = v*r-(n+1)+1 by ring,Real.exp_add]
      gcongr
      linarith [Real.exp_one_lt_d9]
    change _ ≤ Real.exp _ * (64*c)
    have hv := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*c*Real.exp (v*r-n) by positivity)
    linarith only [hv,mul_le_mul_of_nonneg_left hu hp.le]

end XY.Square.Near
