module

public import XXZ.FrostSlab

/-!
# Volume normalization and the exact checkerboard observable of the averaged wave
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem block_abs (ho : 2 ∣ L+3) (F : Finset Cell) (i : Site L) (σ : Config (Site L)) :
    |block ho F i σ| ≤ 1 := by
  rw [block,abs_div,abs_of_nonneg (show 0 ≤ (F.card:ℝ) by positivity)]
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp [read_abs]

theorem slab_range (ho : 2 ∣ L+3) (F : Finset Cell) (σ : Config (Site L)) :
    slabSum ho F σ ∈ Set.Icc (0:ℝ) (volume L) := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have he : ∑ _ : Site L, (1:ℝ) = volume L := by simp [volume]
  rw [← he]
  exact sum_le_sum fun i _ => by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (block_abs ho F i σ) 2

theorem slab_value (ho : 2 ∣ L+3) (hv : mass ψ = 1) (R : ℕ) :
    (ev ψ (diag (slabSum ho (square R)))).re = volume L * Cusp.detector R (averaged L ψ) := by
  rw [slabMatrix,← Complex.coe_smul,ev_smul,Complex.re_ofReal_mul]
  simp only [ev_sum,Complex.re_sum,slab ho hv,← Finset.mul_sum,Cusp.detector,checkerWindow]
  ring

theorem pointwise (V : Field X) (v : Wave X) :
    (ev v (diag V)).re = ∑ σ, ‖v σ‖^2 * V σ := by
  simp only [ev,diag,mulVec_diagonal,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.ofReal_re,mul_comm]

theorem normed (ho : 2 ∣ L+3) (hv : mass ψ = 1) (R : ℕ) :
    Cusp.detector R (averaged L ψ) ∈ Set.Icc (0:ℝ) 1 := by
  have h := slab_value ho hv R
  rw [pointwise] at h
  constructor
  · apply le_of_mul_le_mul_left _ (volume_pos L)
    rw [← h,mul_zero]
    exact sum_nonneg fun σ _ => mul_nonneg (sq_nonneg _) (slab_range _ _ _).1
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [← h,mul_one]
  exact (sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left
    (slab_range ho (square R) σ).2 (sq_nonneg ‖ψ σ‖))).trans (by rw [← sum_mul,← mass,hv,one_mul])

end XY.Square.Frost
