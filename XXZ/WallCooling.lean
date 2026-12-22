module

public import XXZ.WallTrace
public import XXZ.HeatTangent

/-!
# Exponential cooling bound at the center, with no restriction on the limiting sequence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {t K β : ℝ}

theorem subsets {I : Type} [Fintype I] (s : ℝ) :
    (∑ F : Index I, Real.exp (s * F.card)) = (1 + Real.exp s) ^ (Fintype.card I) := by
  have he := Finset.prod_one_add (f := fun _ : I => Real.exp s) univ
  rw [prod_const,card_univ,powerset_univ] at he
  rw [he]
  exact sum_congr rfl fun F _ => by rw [prod_const,← Real.exp_nat_mul,mul_comm]

theorem box_cooling (ht : 0 < t) (hk : 128*t ≤ K) (hL : Even (L+3)) (hβ : 0 < β) :
    β * (thermalPressure t K (2*K) β L - boxPressure t K (2*K) L) ≤
      Real.log 2 / volume L + 2 * Real.exp (-β * (K/2-32*t)) := by
  obtain ⟨v,hs⟩ := exists_solution (regular L) ht (show 64*t ≤ K/2 by linarith)
  have hu := full_bound hs hL hβ
  rw [subsets] at hu
  have hz := Heat.Z_pos (hamiltonian_hermitian t K (2*K) L) β
  let r := Real.exp (-β*(K/2-32*t))
  have hr : 0 < 1 + r := by unfold r; positivity
  have he := Real.log_le_log (mul_pos (Real.exp_pos _) hz) hu
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ hr.ne'),Real.log_pow] at he
  have hv : (Fintype.card (Edge L):ℝ) = volume L * 2 := by simp [Edge,volume]
  rw [hv] at he
  have hl : Real.log (1+r) ≤ r := by linarith [Real.log_le_sub_one_of_pos hr]
  have hp := volume_pos L
  change β * (Real.log (Heat.Z β (hamiltonian t K (2*K) L)) / (β * volume L) - _) ≤
    Real.log 2 / volume L + 2*r
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

theorem center_cooling (ht : 0 < t) (hk : 128*t ≤ K) (hβ : 0 < β) :
    β * (heatPressure t K (2*K) β - pressure t K (2*K)) ≤
      2 * Real.exp (-β * (K/2-32*t)) := by
  have hf : ∃ᶠ L : ℕ in atTop, Even (L+3) :=
    frequently_atTop.mpr (fun n => ⟨2*n+1,by omega,⟨n+2,by omega⟩⟩)
  obtain ⟨u,hu,he⟩ := exists_seq_forall_of_frequently hf
  have ha := ((Heat.heat_limit t K (2*K) hβ).sub (box_pressure_limit t K (2*K))).const_mul β
  have hb := ((tendsto_const_nhds (x := Real.log 2)).div_atTop volume_atTop).add_const
    (2 * Real.exp (-β*(K/2-32*t)))
  rw [zero_add] at hb
  exact le_of_tendsto_of_tendsto (ha.comp hu) (hb.comp hu)
    (Eventually.of_forall fun n => box_cooling ht hk (he n) hβ)

end XY.Square.Walls
