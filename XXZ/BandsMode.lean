module

public import XXZ.BandsOrigin

/-!
# Pointwise infrared bound and normalization of the mixed XXZ energy measure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}

def spectrum (hg : Ground t K (2*K) L ψ) (q : Bool) (p : Site L) : Law :=
  (volume L)⁻¹ •
    (read hg.positive.isHermitian (Momentum.sample q (cosWave p) *ᵥ ψ) +
      read hg.positive.isHermitian (Momentum.sample q (sinWave p) *ᵥ ψ))

theorem spectrum_apply (hg : Ground t K (2*K) L ψ) (q : Bool) (p : Site L) (f) :
    spectrum hg q p f =
    (read hg.positive.isHermitian (Momentum.sample q (cosWave p) *ᵥ ψ) f +
      read hg.positive.isHermitian (Momentum.sample q (sinWave p) *ᵥ ψ) f) / volume L := by
  rw [div_eq_inv_mul]; rfl

theorem spectrum_nonneg (hg : Ground t K (2*K) L ψ) (q : Bool) (p : Site L)
    (hle : ∀ x, 0 ≤ x → f x ≤ g x) : spectrum hg q p f ≤ spectrum hg q p g := by
  rw [spectrum_apply,spectrum_apply]
  exact div_le_div_of_nonneg_right (add_le_add (read_mono _ hg.positive _ hle)
    (read_mono _ hg.positive _ hle)) (volume_pos _).le

theorem zero_moment (hg : Ground t K (2*K) L ψ) (q : Bool) (p : Site L) :
    spectrum hg q p 1 = structureFactor q ψ p := by
  rw [spectrum_apply,read_one,read_one]
  rfl

theorem first_moment (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K) (hg : Ground t K (2*K) L ψ)
    (q : Bool) (p : Site L) :
    spectrum hg q p id =
      2 * (Momentum.offset q t K (inBox L ψ) + slope q t K (inBox L ψ)*gamma p) := by
  obtain ⟨m,hm⟩ := has_count hl ht hk hg
  have hh := first_sum hl ht hg hm q p
  simp only [Momentum.first,osc_shift hg (sample_adj _ _),two_mul (α:=ℂ),Complex.add_re] at hh
  rw [spectrum_apply,read_op,read_op,atOp_id,div_eq_iff (volume_pos _).ne']
  linarith only [hh]

theorem capped (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (q : Bool) (hp : gamma p < 1) :
    Capped (spectrum hg q p) (1 / (8*Instrument.weight q t K*(1-gamma p))) := by
  refine ⟨fun {_ _} hf => spectrum_nonneg hg q p hf,fun b => ?_⟩
  have hw : 0 < Instrument.weight q t K := by cases q <;> simp [Instrument.weight] <;> linarith
  have hd : 0 < Momentum.strength q t K (lap p) :=
    mul_pos hw (mul_pos (by norm_num) (sub_pos.mpr hp))
  have he := add_le_add
    (inverse_bound hl ht.le hk.le hg (cos_eig p) (lap_pos p) hd b)
    (inverse_bound hl ht.le hk.le hg (sin_eig p) (lap_pos p) hd b)
  rw [wave_sum,← mul_add,Momentum.strength,lap] at he
  rw [spectrum_apply,div_le_div_iff₀ (volume_pos _) (by have := sub_pos.mpr hp; positivity)]
  linarith only [he]

def blended (hg : Ground t K (2*K) L ψ) (a : ℝ) (p : Site L) : Law :=
  mix a (spectrum hg false p) (spectrum hg true p)

theorem infrared (hl : Even (L+3)) (hk : 0 < K)
    (hg : Ground (1/2) K (2*K) L ψ) (hp : gamma p < 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Capped (blended hg a p) ((1-a+a/K)/(8*(1-gamma p))) := by
  have hx := capped hl (by norm_num) hk hg false hp
  have hz := capped hl (by norm_num) hk hg true hp
  unfold blended
  convert hx.mix hz ha ha' using 1
  norm_num [Instrument.weight]
  have hu := sub_pos.mpr hp
  field_simp

end XY.Square.Bands
