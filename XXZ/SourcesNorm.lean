module

public import XXZ.SourcesDrive

/-!
# Volume-independent perturbation norms for the real tilted Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def allowance (X Y : κ → ℝ) := ∑ i, (|X i| * 2 + |Y i| * 2)

theorem local_norm (i : Site L) (x y : ℝ) : ‖localField i x y‖ ≤ |x| * 2 + |y| * 2 := by
  have h₁ : ‖pauliX i‖ ≤ 2 := by
    refine (norm_add_le ..).trans ?_
    linarith [Selection.ladder_op_norm i true,Selection.ladder_op_norm i false]
  have h₂ : ‖W i‖ ≤ 2 := by
    rw [W,norm_smul,Complex.norm_I,one_mul]
    refine (norm_sub_le ..).trans ?_
    linarith [Selection.ladder_op_norm i true,Selection.ladder_op_norm i false]
  rw [localField]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

theorem profile_norm (P : κ → Site L) (X Y : κ → ℝ) :
    ‖profile P X Y 1‖ ≤ allowance X Y := by
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [mul_one]
  exact local_norm ..

theorem background_norm (L : ℕ) : ‖background L‖ ≤ 2 := by
  rw [background,show profile (id : Site L → _) (flat L) 0 0 =
      profile id (flat L) 0 1 by simp [profile]]
  refine (profile_norm ..).trans_eq ?_
  rw [← flat_total L]
  exact sum_congr rfl fun i _ => by simp [abs_of_pos (flat_pos L i),mul_comm]

def amplitude (s : ℝ) (X Y : κ → ℝ) := s*(s*2+allowance X Y)

theorem perturbation (hs : 0 ≤ s) (p : Parameters) (P : κ → Site L) (X Y : κ → ℝ) :
    ‖generator p s P X Y - Pin.gen p L‖ ≤ amplitude s X Y := by
  rw [generator,drive,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (norm_add_le ..).trans (add_le_add ?_ (profile_norm ..))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (background_norm L) hs

theorem ev_le (v : Wave (Site L)) (hv : mass v = 1) (H G : Op (Site L)) :
    (ev v H).re - (ev v G).re ≤ ‖H-G‖ := by
  rw [← Complex.sub_re,← ev_sub]
  exact (Complex.re_le_norm _).trans ((val_bound _ _).trans_eq (by rw [hv,mul_one]))

end XY.Square.Sources
