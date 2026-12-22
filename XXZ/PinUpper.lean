module

public import XXZ.PinUniform

/-!
# A total-excess bound for the unaveraged complex order parameter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

theorem modulus_point [Fintype X] (v : Wave X) (j : X) :
    2 * ‖ev v (ladder j false)‖ ≤ (ev (modulus v) (pauliX j)).re := by
  rw [pauliX,← show (ladder j false)ᴴ = ladder j true from ladder_adj ..,
    ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [ev,ev,Complex.re_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun σ _ => ?_)
  rw [ladder_action_dec,ladder_action_dec]
  split <;> simp [modulus]

theorem point_rate (hp : Zone p.1 p.2.1) (hs : 0 < s) (hv : mass v = 1) (j : Site L) :
    2 * ‖ev v (ladder j false)‖ +
      (bottom p L - energy p.1 p.2.1 p.2.2 L v) / s ≤ rate (gen p L) (W j) s := by
  obtain ⟨w,hw⟩ := quarter_surjective _ (modulus v)
  have hu : mass w = 1 := by rw [← quarter_norm,hw,mass_modulus,hv]
  have hl := rate_ge (gen_base hp L) (probe_W j) hs hu
  rw [gen_ev _ hu,← quarter_ev,← quarter_energy,hw,add_comm] at hl
  exact le_trans (add_le_add (modulus_point v j)
    (div_le_div_of_nonneg_right (sub_le_sub_left (energy_modulus hp.pos.le _ _ _ _) _)
      hs.le)) hl

theorem supporting (ht : 0 < p.1) (ha : magnetization p < a) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q p < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 → ∀ i : Site L,
        2 * ‖ev v (ladder i false)‖ <
          a + (energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L) / s := by
  obtain ⟨s,N,hs,hu⟩ := uniform ht ha
  refine ⟨s,N,hs,?_⟩
  intro q hq hv hk L hL v hw i
  have hz : Zone q.1 q.2.1 := ⟨hv,hk⟩
  have hh := (point_rate hz hs hw i).trans_lt (hu q hq hz L hL i)
  rw [bottom_eq] at hh
  rw [← lt_add_neg_iff_add_lt,← neg_div] at hh
  simpa only [neg_mul,neg_sub,sub_neg_eq_add] using hh

end XY.Square.Pin
