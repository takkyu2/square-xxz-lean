module

public import XXZ.ShearAction

/-!
# Stability of a single configuration amplitude after a polynomial insertion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X}

theorem ray (i : X) (b : Bool) (t : ℝ) :
    Good (1 + (t:ℂ) • ladder i b) := by
  have h := ladder_line i b (show (0:ℝ) ≤ 1 by norm_num)
  cases b
  · simpa [pulse,signed] using h.good (t:ℂ) (by simp)
  · simpa [pulse,signed] using h.good (-(t:ℂ)) (by simp)

theorem prefix_bound (hu : Upper.Law u) (l : Word X) {P : ℂ → Op X}
    (hp : Upper.Line n P) (w : ℂ) (hz : 0 < z.im) :
    ‖ev u (wordOp l * P w)‖ ≤ spread n z w * ‖ev u (wordOp l * P z)‖ := by
  induction l using List.reverseRecOn generalizing P with
  | nil => simpa using hu.bound hp w hz
  | append_singleton l d ih =>
    let A := ladder d.1 d.2
    let D (r : ℝ) (y : ℂ) := ev u (wordOp l * (((r:ℂ) • (1:Op X) + A) * P y))
    have hc (y : ℂ) : Continuous (fun r => D r y) := by
      simp only [D,add_mul,Matrix.smul_mul,one_mul,Matrix.mul_add,Matrix.mul_smul,ev_add,ev_smul]
      fun_prop
    have ht : ‖D 0 w‖ ≤ spread n z w * ‖D 0 z‖ := by
      apply le_of_tendsto_of_tendsto
        ((hc w).norm.continuousWithinAt (s := Set.Ioi 0) (x:=0)).tendsto
        (((hc z).norm.const_mul _).continuousWithinAt (s:= Set.Ioi 0) (x:=0)).tendsto
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast (show 0 < r from hr).ne'
      have he (y : ℂ) : D r y =
          (r:ℂ) * ev u (wordOp l * ((1+((r⁻¹:ℝ):ℂ) • A) * P y)) := by
        unfold D
        rw [show (r:ℂ) • (1:Op X) + A =
          (r:ℂ) • (1+((r⁻¹:ℝ):ℂ) • A) by
            rw [smul_add,Complex.ofReal_inv,smul_smul,mul_inv_cancel₀ hr',one_smul],
          Matrix.smul_mul,Matrix.mul_smul,ev_smul]
      rw [he,he,norm_mul,norm_mul,mul_left_comm (spread ..)]
      have hu' := ih (P := fun y => (1+((r⁻¹:ℝ):ℂ) • A)*P y) (hp.left (ray d.1 d.2 r⁻¹))
      exact mul_le_mul_of_nonneg_left hu' (norm_nonneg (r:ℂ))
    obtain ⟨i,b⟩ := d
    simpa only [D,A,Complex.ofReal_zero,zero_smul,zero_add,wordOp_append,wordOp_cons,wordOp_nil,
      mul_one,Matrix.mul_assoc] using ht

theorem row_bound (hu : Upper.Law u) (σ : Config X) (hn : u σ ≠ 0)
    {P : ℂ → Op X} (hp : Upper.Line n P) (w : ℂ) (hz : 0 < z.im) :
    ‖(P w *ᵥ u) σ‖ ≤ spread n z w * ‖(P z *ᵥ u) σ‖ := by
  have he (A : Op X) : ev u (wordOp (matrixWord σ σ) * A) =
      conj (u σ) * (A *ᵥ u) σ := by
    simp [ev,← mulVec_mulVec,unit_action,mul_ite]
  have ht := prefix_bound hu (matrixWord σ σ) hp w hz
  rw [he,he,norm_mul,norm_mul,Complex.norm_conj,mul_left_comm (spread ..)] at ht
  exact le_of_mul_le_mul_left ht (norm_pos_iff.mpr hn)

end XY.Square.Shear
