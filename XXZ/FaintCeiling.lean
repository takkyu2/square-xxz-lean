module

public import XXZ.FaintWindow

/-!
# The maximal order parameter bounds the norm on every growing window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}
variable {N : ι → ℕ}

omit [Fintype X] in
theorem abs_positive (v : Wave X) : 0 ≤ modulus v := fun _ =>
  Complex.nonneg_iff.mpr ⟨norm_nonneg _,rfl⟩

theorem average_positive (L R : ℕ) (v : Wave (Site L)) :
    mass (wide L R false *ᵥ v) ≤ mass (wide L R false *ᵥ modulus v) := by
  rw [← mass_modulus (wide L R false *ᵥ v)]
  refine Tower.mass_mono (abs_positive _) ?_
  intro σ
  simp only [wide,collective,smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,modulus,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (volume_pos R)),Complex.ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Complex.nonneg_iff.mpr ⟨(inv_pos.mpr (volume_pos R)).le,rfl⟩)
  have cast {a b : ℝ} (h : a ≤ b) : (a:ℂ) ≤ b := Complex.le_def.mpr ⟨h,rfl⟩
  apply le_trans (cast (norm_sum_le ..))
  rw [Complex.ofReal_sum]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [ladder_apply,ladder_apply]
  split <;> simp [modulus]

def half (p : Parameters) := magnetization p / 2

theorem half_nn (p : Parameters) : 0 ≤ half p := div_nonneg (M_nonneg ..) (by norm_num)

theorem Scope.ceiling (h : Scope l N) (hu : Soft l α) (hv : ∀ᶠ i in F, mass (α i) = 1)
    (ht : 0 < p.1) (hd : (half p)^2 < d) :
    ∀ᶠ i in F, mass (avg l N i *ᵥ α i) < d := by
  let b := 2*√d
  have hp : 0 < d := (sq_nonneg _).trans_lt hd
  have hm : magnetization p < b := by
    have hh := Real.lt_sqrt_of_sq_lt hd
    unfold half at hh
    unfold b
    linarith only [hh]
  obtain ⟨a,ha,hab⟩ := exists_between hm
  have hn : 0 ≤ magnetization p := M_nonneg ..
  obtain ⟨c,r,n,hc,hr,hr',hca,h₁⟩ := Tower.choose_degree (hn.trans ha.le) hab
  have hr'' : r < d := by
    unfold b at hr'
    rw [mul_pow,Real.sq_sqrt hp.le] at hr'
    linarith only [hr']
  have hh := ((h.ratio 2).const_mul (n:ℝ)).const_add r
  rw [mul_zero,add_zero] at hh
  have he := (h.series hu.abs c n).avg ht ha (inv_pos.mpr hc) N
  filter_upwards [h.inj,he,hv,hh.eventually (gt_mem_nhds hr'')] with i hi hj hk hl
  by_contra! hu'
  have h₂ := (le_trans (show r+n*(2/volume (N i)) ≤ d from le_of_lt hl)
    (hu'.trans (average_positive _ _ _)))
  have hv' := (mass_modulus _).trans hk
  have hx := h₁.trans (Tower.scaled_growth (Tower.wide_pos _ _) (Tower.normal hi)
    hc.le hr (abs_positive _) hv' h₂)
  have hy := Tower.gain (Tower.wide_pos (l.L i) (N i)) hc.le (abs_positive _) hv' n
  exact Tower.contradiction_bound hc hca hx hy hj (by rw [mul_inv_cancel₀ hc.ne'])

end XY.Square.Faint
