module

public import XXZ.KickField
public import XXZ.KickMax

/-!
# Compactness of insertion pressures on the open positive half-line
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

theorem Jet.bounded (h : Jet d n P G) :
    ∃ a : ℝ, ∀ᶠ i in F, |pay d (main d n P) i| ≤ a := by
  obtain ⟨a,ha,hb⟩ := h.tight
  refine ⟨1+a,?_⟩
  filter_upwards [hb,(tendsto_iff_norm_sub_tendsto_zero.mp h.exact).eventually
    (ge_mem_nhds zero_lt_one)] with i hi hj
  rw [sub_zero,Real.norm_eq_abs] at hj
  have hu : |gain d (main d n P) i| ≤ a := by
    have hs := d.pos i
    rw [gain,abs_div,abs_of_pos (show 0 < 2*d.s i ^ 2 by positivity),div_le_iff₀ (by positivity)]
    nlinarith only [hi,mul_nonneg ha (sq_nonneg (d.s i))]
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp hj,abs_le.mp hu]))

theorem fee_le (d : Clock l) (m : Pts l) {i : ι} (h : Stable (P i)) (hx : 0 < x) :
    fee d m P i x ≤ x + pay d P i := by
  have hh : ‖wind (stem d m i) (P i) x‖ ≤ Real.exp (x*d.s i^2) * ‖P i‖ := by
    apply (norm_mul_le ..).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_norm (stem_vertical d m i).herm _ hx.le
    intro v hv
    rw [stem,← Complex.coe_smul,ev_smul,Complex.re_ofReal_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mp ((probe_W _).size v hv)).2
  have hs := d.pos i
  have hu := wind_pos (stem d m i) h (x:ℂ)
  have hl := Real.log_le_log (sq_pos_of_pos hu) (pow_le_pow_left₀ hu.le hh 2)
  rw [mul_pow,Real.log_mul (by positivity) (pow_ne_zero _ (norm_ne_zero_iff.mpr h.direct.unit.ne_zero)),
    ← Real.exp_nat_mul,Real.log_exp,Nat.cast_ofNat] at hl
  rw [fee,price,pay,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem fee_limit {U : Ultrafilter ι} {l : Road (U : Filter ι) p} {d : Clock l}
    {n : ℕ} {P : Ops l} {G : ProbeValue l}
    (h : Jet d n P G) (m : Pts l) (x : ℝ) :
    ∃ a, Tendsto (fun i => fee d m (main d n P) i x) U (𝓝 a) := by
  obtain ⟨Q,hq,he⟩ := h.force m x
  obtain ⟨a,ha⟩ := hq.bounded
  have ht : Metric.closedBall (0:ℝ) a ∈ U.map (pay d (main d n Q)) := by
    change ∀ᶠ i in (U : Filter ι), pay d (main d n Q) i ∈ Metric.closedBall 0 a
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ha
  obtain ⟨b,_,hb⟩ := (isCompact_closedBall (0:ℝ) a).ultrafilter_le_nhds' _ ht
  exact ⟨b,(show Tendsto (pay d (main d n Q)) U (𝓝 b) from hb).congr fun i => (he i).symm⟩

end XY.Square.Kick
