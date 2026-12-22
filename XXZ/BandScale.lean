module

public import XXZ.KickCut
public import XXZ.FaintCeiling
public import XXZ.AimUniform

/-!
# Normalization in the vanishing-total-excess space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def rescale (v : Wave X) := (↑(√(mass v))⁻¹:ℂ) • v

theorem rescale_ok (hv : 0 < mass v) : mass (rescale v) = 1 := by
  simp [rescale,mass_smul,Complex.norm_real,Real.norm_eq_abs,inv_pow,
    Real.sq_sqrt hv.le,hv.ne']

theorem rescale_cost (p : Parameters) (u : Wave (Site L)) :
    Faint.cost p (rescale u) = Faint.cost p u / mass u := by
  simp [rescale,cost_scale,Complex.norm_real,Real.norm_eq_abs,inv_pow,
    Real.sq_sqrt (mass_nonneg _),div_eq_inv_mul]

theorem regular (h : Mild l α) (hu : ∀ᶠ i in F, mass (α i) = 1) :
    ∃ β, Soft l β ∧ (∀ᶠ i in F, mass (β i) = 1) ∧ Tiny l (fun i => β i - α i) := by
  have hh := h.small
  obtain ⟨v,hv,he⟩ := h
  have hm : Tendsto (fun i => mass (v i)) F (𝓝 1) := by
    have ht := (he.masses hh).add_const 1
    rw [zero_add] at ht
    refine ht.congr' (hu.mono fun i hi => ?_)
    rw [hi,sub_add_cancel]
  have h₁ := (hm.eventually (lt_mem_nhds zero_lt_one)).mono fun i hi => rescale_ok hi
  refine ⟨fun i => rescale (v i),⟨⟨1,h₁.mono fun i hi => hi.le⟩,?_⟩,h₁,?_⟩
  · simp only [rescale_cost]
    have he := hv.zero.div hm one_ne_zero
    rw [zero_div] at he
    exact he
  have ht : Tendsto (fun i => (↑(√(mass (v i)))⁻¹:ℂ)-1) F (𝓝 0) := by
    have hh := ((Complex.continuous_ofReal.tendsto _).comp hm.sqrt).inv₀ (by simp) |>.sub_const 1
    simpa using hh
  have hc : Tiny l (fun i => rescale (v i) - v i) := by
    have hx := (ht.norm.pow 2).mul hm
    simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hx
    unfold Tiny
    refine hx.congr fun i => ?_
    change ‖(↑(√(mass (v i)))⁻¹:ℂ) - 1‖^2 * mass (v i) = mass (rescale (v i) - v i)
    rw [rescale,← mass_smul,sub_smul,one_smul]
  simpa only [sub_add_sub_cancel] using hc.add he

theorem mild_flat (h : Flat d α) : Mild l α :=
  ⟨_,h.soft_approx,h.still⟩

theorem trial_soft (h : Trial d α) : Soft l α := by
  refine ⟨h.flat.small,?_⟩
  have ht := h.low.mul (d.zero.pow 6)
  rw [zero_mul] at ht
  exact ht.congr fun i => div_mul_cancel₀ _ (pow_ne_zero _ (d.pos i).ne')

end XY.Square.Band
