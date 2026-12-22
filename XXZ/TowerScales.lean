module

public import XXZ.TowerUpper
public import XXZ.TowerWindow

/-!
# A fixed polynomial degree followed by a sufficiently large fixed window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}

theorem choose_degree (ha : 0 ≤ a) (hb : a < b) :
    ∃ (c r : ℝ) (n : ℕ), 0 < c ∧ 0 ≤ r ∧ r < b^2/4 ∧ c*a < 2 ∧
      (1 + 4/(2-c*a))^2 ≤ (c^2*r)^n := by
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  have hp := ha.trans_lt hd
  obtain ⟨r,hr,hr'⟩ := exists_between
    (show d^2/4 < b^2/4 by nlinarith [sq_pos_of_pos (sub_pos.mpr hd')])
  let c := 2/d
  have hc : 0 < c := by unfold c; positivity
  have hx : 1 < c^2*r := by
    unfold c
    field_simp
    linarith only [hr]
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hx
    |>.eventually (eventually_ge_atTop ((1+4/(2-c*a))^2))).exists
  refine ⟨c,r,n,hc,by linarith [sq_nonneg d],hr',?_,hn⟩
  unfold c
  field_simp
  linarith

theorem contradiction_bound (hc : 0 < c) (ha : c*a < 2)
    {x y z : ℝ} (hx : (1+4/(2-c*a))^2 ≤ x)
    (hy : x - √x ≤ c*y) (hz : 2*y ≤ a*x + z) (hl : c*z ≤ 1) : False := by
  have hp := sub_pos.mpr ha
  have h₁ : 1 + 4/(2-c*a) ≤ √x := Real.le_sqrt_of_sq_le hx
  have h₂ : 1 < √x := (lt_add_of_pos_right _ (by positivity : 0 < 4/(2-c*a))).trans_le h₁
  have h₃ : 4 ≤ (√x - 1)*(2-c*a) := (div_le_iff₀ hp).mp (by linarith)
  have h₄ : 4 ≤ √x*(2-c*a) := by linarith
  have h₅ := mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg x)
  have h₆ := Real.sq_sqrt (le_trans (sq_nonneg _) hx)
  linarith only [hy,mul_le_mul_of_nonneg_left hz hc.le,hl,h₂,h₅,h₆,
    congrArg (fun u => c*a*u) h₆]

theorem choose_window (hr : r < a) (n : ℕ) (c C s : ℝ) :
    ∃ R : ℕ, r + n*(2 / volume R) < a ∧
      c * (48*C*budget c n ^ 2 / volume R / s) ≤ 1 := by
  have ht (D : ℝ) : Tendsto (fun R => D/volume R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop volume_atTop
  have he := (((ht 2).const_mul (n:ℝ)).const_add r)
  have hu := (((ht (48*C*budget c n^2)).div_const s).const_mul c)
  rw [mul_zero,add_zero] at he
  rw [zero_div,mul_zero] at hu
  exact ((he.eventually (gt_mem_nhds hr)).and
    (hu.eventually (ge_mem_nhds zero_lt_one))).exists

end XY.Square.Tower
