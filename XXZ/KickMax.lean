module

public import XXZ.KickValue
public import XXZ.FaintCommuting

/-!
# Quadratic upper and lower tests with a common trial state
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

theorem Jet.diff (h : Jet d n P G) :
    Tendsto (fun i => ‖main d n P i - d.stop n i‖) F (𝓝 0) := by
  obtain ⟨a,ha⟩ := h.size
  have ht := d.sq0.mul_const a
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [ha] with i hi
  rw [main,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

theorem Jet.best (h : Jet d n P G) (hn : 0 < n) :
    ∃ α : Vecs l, Flat d α ∧ ∀ i, gain d (main d n P) i = slope d (main d n P) α i := by
  choose α ha hb using fun i => max_norm (main d n P i)
  have hu : Faint.Small l α := ⟨1,Eventually.of_forall fun i => (ha i).le⟩
  have he := hu.tiny (A₁:=fun i => main d n P i - d.stop n i) h.diff
  simp only [sub_mulVec] at he
  have hh := ((h.limit.pow 2).sub (he.masses (hu.map (A₁:=d.stop n)
    (Eventually.of_forall (d.norm n)))))
  simp only [hb,one_pow,sub_zero,sub_sub_cancel] at hh
  refine ⟨α,⟨Eventually.of_forall ha,?_⟩,fun i => by rw [gain,slope,hb]⟩
  have hg := (tendsto_const_nhds (x:=(1:ℝ))).sub hh
  rw [sub_self] at hg
  refine squeeze_zero (fun _ => mass_nonneg _) ?_ hg
  intro i
  have hz := cold_loss (l.z i) (α i) (d.span_pos i).le
  rw [← d.one,ha] at hz
  apply hz.trans
  apply sub_le_sub le_rfl
  have hc := mass_short (d.stop 1 i *ᵥ α i) (d.norm (n-1) i)
  rwa [mulVec_mulVec,d.plus,Nat.sub_add_cancel hn] at hc

theorem Jet.upper (h : Jet d n P G) (hn : 0 < n) :
    ∃ α : Vecs l, Flat d α ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in F, pay d (main d n P) i ≤ G i (α i) + ε := by
  obtain ⟨u,hu,he⟩ := h.best hn
  refine ⟨u,hu,fun ε hε => ?_⟩
  have hh := h.exact.add (h.read hu)
  rw [add_zero] at hh
  filter_upwards [hu.unit,hh.eventually (ge_mem_nhds hε)] with i hi hj
  have hm := (mass_short (u i) (d.norm n i)).trans_eq hi
  rw [he] at hj
  linarith only [hj,div_nonneg (sub_nonneg.mpr hm) (sq_nonneg (d.s i))]

theorem Jet.test (h : Jet d n P G) (ha : Trial d α) (he : 0 < ε) :
    ∀ᶠ i in F, G i (α i) ≤ pay d (main d n P) i + ε := by
  have hh := h.exact.add (h.lower ha)
  rw [add_zero] at hh
  filter_upwards [ha.unit,hh.eventually (le_mem_nhds (neg_lt_zero.mpr he))] with i hi hj
  linarith only [hj,slope_le (α:=α) d (main d n P) hi]

end XY.Square.Kick
