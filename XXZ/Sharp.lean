module

public import XXZ.Debits
public import XXZ.Hard

/-!
# Certified upper bound on the kinetic gain per missing particle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Diag Finset

variable {ω : State}

theorem budget (h : HardSquare ω) (r : Bool) :
    656 * Diag.mean (view ω r) (fun σ => (total (code σ) : ℝ)) ≤
    113933264399505 * (41 - 82 * rho ω) := by
  let m := view ω r
  have ha : m ∈ ensembles I := h.1.1 _ _
  have ht := mean_le (view_rep h.1 r)
    (F := fun σ => 656 * ((total (code σ) : ℝ) + inflow (code σ)))
    (G := fun σ => 113933264399505 * (41 - (covered (code σ) : ℝ)) + 656 * (outflow (code σ) : ℝ))
    (fun σ hp => checked_bound (admissible h r σ hp))
  rw [mean_mul,mean_add,mean_add,mean_mul,mean_mul,mean_sub,mean_const
    (show view ω r ∈ ensembles I from ha),count_mean h.1,flow_eq h.1] at ht
  rw [mul_add] at ht
  exact le_of_add_le_add_right ht

theorem motion_budget (h : HardSquare ω) (r : Bool) :
    656 * (800000000000 * ∑ e ∈ edges, hopping (view ω r) e) ≤
    113933264399505 * (41 - 82 * rho ω) := by
  rw [← value_sum h]
  apply le_trans _ (budget h r)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (sum_le_sum fun e he => charge_bound h r he) ?_
  rw [← mean_over (view ω r) edges (fun e σ => (debit σ e : ℝ))]
  apply mean_le (view_rep h.1 r)
  intro σ _
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (debit_total σ)

theorem bound (h : HardSquare ω) :
    kinetic ω ≤ (22786652879901 / 16000000000000) * defect ω := by
  have hs : (∑ e ∈ edges, hopping (view ω false) e) +
      ∑ e ∈ edges, hopping (view ω true) e = 25 * kinetic ω := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ edges, kinetic ω :=
        sum_congr rfl fun _ he => motion h.1 (is_near (edges_iff.mp he))
      _ = _ := by rw [sum_const,edge_count,nsmul_eq_mul]; norm_num
  have ht := add_le_add (motion_budget h false) (motion_budget h true)
  rw [← mul_add,← mul_add,hs] at ht
  unfold defect
  linarith only [ht]

theorem certified : Csquare ≤ 22786652879901 / 16000000000000 := by
  apply csSup_le (s := ratios) ⟨0,ratios_zero⟩
  rintro _ ⟨ω,h,hp,rfl⟩
  exact (div_le_iff₀ hp).mpr (bound h)

theorem strict : Csquare < 1.4241659 := lt_of_le_of_lt certified (by norm_num)

end XY.Square.Price
