module

public import XXZ.DriveInsert

/-!
# Limits of bounded quadratic forms without normalization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem bounded_limit {u : ι → ℝ} (h : ∀ᶠ i in (𝒰 : Filter ι), |u i| ≤ a) :
    Tendsto u 𝒰 (𝓝 (limUnder (𝒰 : Filter ι) u)) := by
  have ht : Metric.closedBall (0:ℝ) a ∈ 𝒰.map u := by
    change ∀ᶠ i in (𝒰 : Filter ι), u i ∈ Metric.closedBall 0 a
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using h
  obtain ⟨b,_,hb⟩ := (isCompact_closedBall (0:ℝ) a).ultrafilter_le_nhds' _ ht
  have hb' : Tendsto u 𝒰 (𝓝 b) := hb
  rwa [hb'.limUnder_eq]

def weight (l : Road (𝒰 : Filter ι) p) (α : Vecs l) :=
  limUnder (𝒰 : Filter ι) (fun i => mass (α i))

def value (l : Road (𝒰 : Filter ι) p) (P : Ops l) (α : Vecs l) :=
  limUnder (𝒰 : Filter ι) (fun i => Pulse.val (α i) (P i))

theorem weight_limit (h : Faint.Small l α) :
    Tendsto (fun i => mass (α i)) 𝒰 (𝓝 (weight l α)) := by
  obtain ⟨a,ha⟩ := h
  exact bounded_limit (a:=a) (ha.mono fun i hi => by rwa [abs_of_nonneg (mass_nonneg _)])

theorem value_limit (ha : Bound l P) (h : Faint.Small l α) :
    Tendsto (fun i => Pulse.val (α i) (P i)) 𝒰 (𝓝 (value l P α)) := by
  obtain ⟨a,_,ha⟩ := ha.pos
  obtain ⟨b,hb⟩ := h
  apply bounded_limit (a:=a*b)
  filter_upwards [ha,hb] with i hi hj
  exact (Kick.val_abs ..).trans (by gcongr; exact mass_nonneg _)

def UnitSoft (l : Road (𝒰 : Filter ι) p) (α : Vecs l) :=
  Soft l α ∧ ∀ᶠ i in (𝒰 : Filter ι), mass (α i) = 1

theorem normalized (h : Soft l α) (hw : 0 < weight l α) :
    UnitSoft l (fun i => rescale (α i)) := by
  have ht := weight_limit h.small
  have hu := (ht.eventually (lt_mem_nhds hw)).mono fun _ hi => rescale_ok hi
  refine ⟨⟨⟨1,hu.mono fun _ hi => hi.le⟩,?_⟩,hu⟩
  simp only [rescale_cost]
  simpa only [zero_div,Pi.div_def] using h.zero.div ht hw.ne'

theorem val_scaled (A : Op X) (v : Wave X) :
    Pulse.val (rescale v) A = Pulse.val v A / mass v := by
  rw [Pulse.val,rescale,ev_scale,Complex.smul_re,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,inv_pow,Real.sq_sqrt (mass_nonneg _),div_eq_inv_mul]
  rfl

theorem value_split (hp : Bound l P) (h : Soft l α) :
    value l P α = 0 ∨ ∃ β, UnitSoft l β ∧ value l P α = value l P β * weight l α := by
  have ht := weight_limit h.small
  have hv := value_limit hp h.small
  by_cases hw : 0 < weight l α
  · right
    have hu := normalized h hw
    refine ⟨_,hu,?_⟩
    have hd := hv.div ht hw.ne'
    have hs := value_limit hp hu.1.small
    simp only [val_scaled] at hs
    rw [tendsto_nhds_unique hs hd,div_mul_cancel₀ _ hw.ne']
  left
  have hz : weight l α = 0 := le_antisymm (le_of_not_gt hw)
    (ge_of_tendsto ht (Eventually.of_forall fun _ => mass_nonneg _))
  rw [hz] at ht
  obtain ⟨a,ha⟩ := hp
  apply tendsto_nhds_unique hv
  have hb := ht.const_mul a
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [ha] with i hi
  rw [Real.norm_eq_abs]
  exact (Kick.val_abs ..).trans (mul_le_mul_of_nonneg_right hi (mass_nonneg _))

end XY.Square.Drive
