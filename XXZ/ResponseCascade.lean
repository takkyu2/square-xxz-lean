module

public import XXZ.ResponseInsert

/-!
# A telescoping bound for an arbitrary string of insertions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}

def quotient (φ : Op X →L[ℂ] ℂ) (J : ℂ → Op X) (d : Word X) (z : ℂ) :=
  φ (J z * taps d) / φ (J z)

theorem Family.factor (h : Family J) (hr : 0 < r) (hu : r < 1) (hz : z ∈ disk)
    (i : X × Bool) (d : Word X) :
    quotient (test X r) J (i::d) z =
    quot (test X r) J (1 + arm i.1 i.2) (taps d) z * quotient (test X r) J d z := by
  have he := test_ne hr hu ((h.good _ hz).mul (taps_good d))
  rw [quotient,quot,quotient,div_mul_div_cancel₀ he,mul_assoc]
  rfl

theorem Family.cascade (h : Family J) (hr : 0 < r) (hu : r < 1) (hz : z ∈ small)
    (d : Word X) :
    ‖quotient (test X r) J d z‖ ≤ 3^d.length * ‖quotient (test X r) J d 0‖ := by
  induction d with
  | nil =>
    simp [quotient,taps,div_self (test_ne hr hu (h.good _ (small_disk hz))),
      div_self (test_ne hr hu (h.good _ disk_zero))]
  | cons i d ih =>
    have hh := schwarz (h.diffQuot hr hu (taps_good d) (1+arm i.1 i.2))
      (fun _ hw => h.rightQuot hr hu (taps_good d) i.1 i.2 hw) hz
    rw [h.factor hr hu (small_disk hz),h.factor hr hu disk_zero,List.length_cons,
      norm_mul,norm_mul,pow_succ]
    exact (mul_le_mul hh ih (norm_nonneg _) (by positivity)).trans_eq (by ring)

def ratio (U V : Op X) := (U * V).trace / U.trace

theorem quotient_limit (J : ℂ → Op X) (d : Word X) (hz : (J z).trace ≠ 0) :
    Tendsto (fun r => quotient (test X r) J d z) (𝓝[<] (1:ℝ)) (𝓝 (ratio (J z) (taps d))) := by
  have ht (U : Op X) : Tendsto (fun r => test X r U) (𝓝[<] (1:ℝ)) (𝓝 U.trace) := by
    rw [← test_one]
    exact ((test_cont X).clm_apply continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (ht _).div (ht _) hz

theorem Family.ratio_bound (h : Family J) (hz : z ∈ small)
    (hn : (J z).trace ≠ 0) (h₀ : (J 0).trace ≠ 0) (d : Word X) :
    ‖ratio (J z) (taps d)‖ ≤ 3^d.length * ‖ratio (J 0) (taps d)‖ := by
  refine le_of_tendsto_of_tendsto (quotient_limit J d hn).norm
    ((quotient_limit J d h₀).norm.const_mul _) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with r hr hu
  exact h.cascade hr hu hz d

end XY.Square.Response
