module

public import XXZ.DrivePower

/-!
# Polarization with an absolute energy penalty
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cloud

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}

def Tests (p : Parameters) (P : Op (Site L)) (s ε : ℝ) :=
  ∀ v : Wave (Site L), mass v = 1 → Faint.cost p v ≤ s → ‖ev v P‖ ≤ ε

def Shrinks (p : Parameters) (P : Op (Site L)) (s ε : ℝ) :=
  ∀ v : Wave (Site L), mass v = 1 → Faint.cost p v ≤ s → mass (P *ᵥ v) ≤ ε

theorem matrix_le (hv : mass v ≤ 1) (ha : ‖A‖ ≤ C) : mass (A *ᵥ v) ≤ C^2 :=
  (Pulse.mass_bound ..).trans ((mul_le_of_le_one_right (sq_nonneg _) hv).trans
    (pow_le_pow_left₀ (norm_nonneg _) ha 2))

theorem Tests.scale (h : Tests p P s ε) (hs : 0 < s) (he : 0 ≤ ε) (ha : ‖P‖ ≤ 2)
    (v : Wave (Site L)) :
    ‖ev v P‖ ≤ ε*mass v + 3*Faint.cost p v/s := by
  have hm := mass_nonneg v
  have hc := cost_nn p v
  by_cases hh : s*mass v ≤ Faint.cost p v
  · refine (ev_bound ..).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    have h₁ := (Pulse.mass_bound v P).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ha 2) hm)
    have h₂ : 3*mass v ≤ 3*Faint.cost p v/s := by
      rw [le_div_iff₀ hs]
      linarith only [hh]
    linarith only [h₁,h₂,hm]
  have hv : 0 < mass v := pos_of_mul_pos_right (hc.trans_lt (lt_of_not_ge hh)) hs.le
  have hx := h (rescale v) (rescale_ok hv) (by rw [rescale_cost,div_le_iff₀ hv]; exact le_of_not_ge hh)
  rw [rescale,ev_scale,norm_smul,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt hv.le,abs_of_pos (inv_pos.mpr hv),inv_mul_le_iff₀ hv] at hx
  exact hx.trans (by rw [mul_comm (mass v)]; exact le_add_of_nonneg_right (by positivity))

theorem mixed (v w : Wave X) (A : Op X) :
    4 * br w (A *ᵥ v) = ev (v+w) A - ev (v-w) A +
      Complex.I * (ev (v+Complex.I • w) A - ev (v-Complex.I • w) A) := by
  simp only [← br_ev,mulVec_add,mulVec_sub,mulVec_smul,add_br,sub_br,br_add,br_sub,
    br_smul,smul_br,Complex.conj_I]
  linear_combination (br w (A *ᵥ v)*2 - br v (A *ᵥ w)*2) * Complex.I_sq

theorem Tests.pair (h : Tests p P s ε) (hs : 0 < s) (he : 0 ≤ ε) (ha : ‖P‖ ≤ 2)
    (v w : Wave (Site L)) :
    ‖br w (P *ᵥ v)‖ ≤ ε*(mass v + mass w) + 3*(Faint.cost p v + Faint.cost p w)/s := by
  have hh (a : Wave (Site L)) :
      ‖ev (v+a) P-ev (v-a) P‖ ≤ 2*(ε*(mass v+mass a)+3*(Faint.cost p v+Faint.cost p a)/s) := by
    have h₁ := congrArg Complex.re (Faint.parallelogram v a (free p L))
    have h₂ := congrArg Complex.re (Faint.parallelogram v a 1)
    simp only [ev_one,two_mul,Complex.add_re,Complex.ofReal_re] at h₁ h₂
    apply (norm_sub_le ..).trans ((add_le_add (h.scale hs he ha _) (h.scale hs he ha _)).trans_eq ?_)
    unfold Faint.cost
    linear_combination ε * h₂ + (3/s) * h₁
  have h₀ := hh (Complex.I • w)
  rw [mass_smul,cost_scale,Complex.norm_I,one_pow,one_mul,one_mul] at h₀
  have h₁ := norm_add_le (ev (v+w) P-ev (v-w) P)
    (Complex.I*(ev (v+Complex.I • w) P-ev (v-Complex.I • w) P))
  rw [← mixed,norm_mul,norm_mul,Complex.norm_I,one_mul] at h₁
  norm_num at h₁
  linarith only [h₁,h₀,hh w]

end XY.Square.Cloud
