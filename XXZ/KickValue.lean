module

public import XXZ.KickAttain

/-!
# The exact logarithm and the quadratic increment have the same rescaled limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}
variable {ι : Type} {F : Filter ι} {l : Road F p}
  {α β γ : Vecs l} {P Q R S M₁ M₂ : Ops l} {m j : Pts l} {r₁ : ι → ℝ}
variable {d : Clock l} {n₁ n₂ : ℕ} {G H₁ H₂ : ∀ i, Wave (Site (l.L i)) → ℝ}

theorem stop_one (d : Clock l) (n : ℕ) : ∀ᶠ i in F, ‖d.stop n i‖ = 1 := by
  filter_upwards [l.zone] with i hi
  have h := gen_base hi (l.L i)
  rw [Clock.stop,cold_eq,← Complex.coe_smul,← exp_peak,peak_scaled h.herm
    (mul_nonneg (Nat.cast_nonneg _) (d.span_pos i).le),h.flat,mul_zero,Real.exp_zero]

theorem Jet.tied (h : Jet d n P G) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ i in F, |‖main d n P i‖-1| ≤ d.s i ^ 2 * a := by
  obtain ⟨a,ha,hb⟩ := h.size.pos
  refine ⟨a,ha,?_⟩
  filter_upwards [hb,stop_one d n] with i hi hj
  have hu := abs_norm_sub_norm_le (main d n P i) (d.stop n i)
  rw [hj,main,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))

theorem Jet.limit (h : Jet d n P G) :
    Tendsto (fun i => ‖main d n P i‖) F (𝓝 1) := by
  obtain ⟨a,_,ha⟩ := h.tied
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => d.s i ^ 2*a) F (𝓝 0) by simpa using d.sq0.mul_const a)
  simpa only [Real.norm_eq_abs] using ha

theorem Jet.tight (h : Jet d n P G) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ i in F, |‖main d n P i‖^2-1| ≤ d.s i ^ 2 * a := by
  obtain ⟨a,ha,hb⟩ := h.tied
  refine ⟨a*3,by positivity,?_⟩
  filter_upwards [hb,h.limit.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))] with i hi hj
  change ‖main d n P i‖ ≤ 2 at hj
  rw [show ‖main d n P i‖^2 - 1 = (‖main d n P i‖+1)*(‖main d n P i‖-1) by ring,abs_mul,abs_of_nonneg (show 0 ≤ ‖main d n P i‖ + 1 by positivity)]
  calc
    _ ≤ (3:ℝ) * (d.s i ^ 2 * a) := mul_le_mul (by linarith) hi (by positivity) (by norm_num)
    _ = _ := by ring

theorem log_est (hx : 1/2 ≤ x) : |Real.log x - (x-1)| ≤ 2 * (x-1)^2 := by
  have hh : 0 < x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hh))]
  apply le_trans (b:=(x-1)^2 / x)
  · linarith only [he,show (x-1)^2/x = x - 1 + (x⁻¹-1) by field_simp; ring]
  rw [div_le_iff₀ hh]
  nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (x-1))]

def pay (d : Clock l) (P : Ops l) (i) := Real.log (‖P i‖^2)/(2*d.s i^2)

theorem Jet.exact (h : Jet d n P G) :
    Tendsto (fun i => pay d (main d n P) i - gain d (main d n P) i) F (𝓝 0) := by
  obtain ⟨a,ha,hb⟩ := h.tight
  have he := h.limit.pow 2
  rw [one_pow] at he
  have ht := d.sq0.mul_const (a^2)
  rw [zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hb,he.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with i hi hj
  have hp := d.pos i
  rw [Real.norm_eq_abs,pay,gain,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*d.s i ^ 2),
    div_le_iff₀ (by positivity)]
  apply (log_est hj).trans
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  linarith only [hh]

end XY.Square.Kick
