module

public import XXZ.Sheet.Strip.Transfer

/-!
# Entry errors and transfer errors

The estimate for a right matrix costs one factor of the dimension.
The estimate for a left matrix uses its pairing with all right matrices.
No trace class formalism is needed.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Transfer

open Matrix Finset

variable {d : Type} [Fintype d] {X Y : Mat d} {c e δ : ℝ}

theorem scalar_twice (x y : ℝ) : 2 * (|x| * |y|) ≤ x*x + y*y := by
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem Tests.eye [DecidableEq d] : Tests (1 : Mat d) 1 := by
  refine ⟨zero_le_one,fun u v => ?_⟩
  rw [one_mulVec,one_mul,energy,energy,dotProduct,dotProduct,dotProduct]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact scalar_twice _ _

theorem Tests.entry (h : Tests Y c) (i j : d) : |Y i j| ≤ c := by
  have he := h.2 (Pi.single i 1) (Pi.single j 1)
  simp [energy, mulVec_single] at he
  linarith

theorem Tests.of_entry (hδ : 0 ≤ δ) (h : ∀ i j, |Y i j| ≤ δ) :
    Tests Y (Fintype.card d * δ) := by
  refine ⟨by positivity,fun u v => ?_⟩
  rw [dotProduct]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  have hb (i j : d) :
      2 * |u i * (Y i j * v j)| ≤ δ * (u i * u i + v j * v j) := by
    rw [abs_mul,abs_mul]
    calc
      _ = |Y i j| * (2 * (|u i| * |v j|)) := by ring
      _ ≤ _ := mul_le_mul (h i j) (scalar_twice _ _) (by positivity) hδ
  have ht (i : d) : 2 * |u i * (Y *ᵥ v) i| ≤
      ∑ j, δ * (u i * u i + v j * v j) := by
    simp only [mulVec,dotProduct,Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => hb i j
  refine (sum_le_sum (fun i _ => ht i)).trans_eq ?_
  have he (i : d) : ∑ j, δ * (u i * u i + v j * v j) =
      δ * ((Fintype.card d:ℝ) * (u i * u i) + energy v) := by
    rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change δ * ((Fintype.card d:ℝ) * energy u + Fintype.card d * energy v) = _
  ring

theorem Prices.of_entry (hδ : 0 ≤ δ) (h : ∀ i j, |X i j| ≤ δ) :
    Prices X ((Fintype.card d:ℝ)^2 * δ) := by
  refine ⟨by positivity,fun Y c hc => ?_⟩
  rw [inner_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (i : d) : |∑ j, X i j * Y i j| ≤ ∑ _j : d, δ*c := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (h i j) (hc.entry i j) (abs_nonneg _) hδ
  refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem Prices.diag [DecidableEq d] {p : d → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) : Prices (diagonal p) 1 := by
  refine ⟨zero_le_one,fun Y c hc => ?_⟩
  rw [inner,show (diagonal p)ᴴ = diagonal p by simp, Matrix.trace]
  simp only [diag_apply,diagonal_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← ht,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (hc.entry i i) (hp i)

theorem Tests.add (hX : Tests X e) (hY : Tests Y c) : Tests (X+Y) (e+c) := by
  refine ⟨add_nonneg hX.1 hY.1,fun u v => ?_⟩
  rw [add_mulVec,dotProduct_add,add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  exact add_le_add (hX.2 u v) (hY.2 u v)

theorem Prices.add (hX : Prices X e) (hY : Prices Y c) : Prices (X+Y) (e+c) := by
  refine ⟨add_nonneg hX.1 hY.1,fun Z t ht => ?_⟩
  rw [inner,conjTranspose_add,Matrix.add_mul,trace_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hX.2 Z t ht) (hY.2 Z t ht))

end Strip.Transfer

end SquareBand
