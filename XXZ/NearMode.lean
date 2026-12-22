module

public import XXZ.NearTerm

/-!
# Double commutators on a bond use just the two endpoint coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

open Instrument

theorem w_le (i : X) : ‖W i‖ ≤ 1 := by
  apply Pulse.norm_by_mass zero_le_one
  intro u
  rw [W,← Upper.skew_eq,smul_mulVec,mass_smul,Complex.norm_I,Upper.skew_mass]

theorem comm_norm (A B : Op X) : ‖adOp A B‖ ≤ 2 * ‖A‖ * ‖B‖ :=
  (norm_sub_le ..).trans (by linarith only [norm_mul_le A B,norm_mul_le B A])

def cut (u : X → ℝ) (i j : X) := (u i:ℂ) • W i + (u j:ℂ) • W j

theorem cut_touched (u : X → ℝ) (i j : X) : Touched i j (cut u i j) := by
  intro B hi hj
  exact ((((hi false).sub_right (hi true)).smul_right _).smul_right _).add_right
    ((((hj false).sub_right (hj true)).smul_right _).smul_right _)

theorem Touched.commutator (ha : Touched i j A) (hb : Touched i j B) :
    Touched i j (adOp A B) := by
  intro C hi hj
  have h1 := ha C hi hj
  have h2 := hb C hi hj
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

theorem Touched.mode_cut (ha : Touched i j A) (hd : i ≠ j) (u : X → ℝ) :
    adOp (Instrument.mode W u) A = adOp (cut u i j) A := by
  let f := fun z => adOp ((u z:ℂ) • W z) A
  rw [Instrument.mode,sum_ad,cut,linear_ad]
  change ∑ z, f z = f i + f j
  rw [← show ∑ z ∈ ({i,j} : Finset X), f z = f i + f j from Finset.sum_pair hd]
  apply Eq.symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  simp only [mem_insert,mem_singleton,not_or] at hz
  have he := ha (W z) (fun b => (yl hz.1 b).smul_left Complex.I)
    (fun b => (yl hz.2 b).smul_left Complex.I)
  unfold f
  rw [smul_ad,adOp,he.eq,sub_self,smul_zero]

theorem cut_le (u : X → ℝ) (i j : X) : ‖cut u i j‖ ≤ |u i|+|u j| := by
  refine (norm_add_le ..).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (w_le _))
    (mul_le_of_le_one_right (abs_nonneg _) (w_le _))

theorem Touched.osc_le (ha : Touched i j A) (hd : i ≠ j) (u : X → ℝ) :
    ‖osc (Instrument.mode W u) A‖ ≤ 8*‖A‖*((u i)^2+(u j)^2) := by
  rw [osc,norm_neg,ha.mode_cut hd,((cut_touched u i j).commutator ha).mode_cut hd]
  have hs : ‖cut u i j‖^2 ≤ 2 * ((u i)^2+(u j)^2) := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (cut_le u i j) 2
    nlinarith only [he,sq_abs (u i),sq_abs (u j),sq_nonneg (|u i|-|u j|)]
  refine (comm_norm ..).trans ((mul_le_mul_of_nonneg_left (comm_norm ..) (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hs (norm_nonneg A)]

end XY.Square.Near
