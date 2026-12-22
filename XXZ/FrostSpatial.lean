module

public import XXZ.FrostForce

/-!
# From finite Gaussian domination to real potentials supported on arbitrary bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem charge_fee (ho : 2 ∣ L+3) (ht : 0 ≤ t) (hk : 0 < K) (v : Wave (Site L)) (e : Edge L)
    (b : ℝ) :
    b * (2*Crown.sign ho e.1*(Mirror.qz v e.1 + Mirror.qz v (tip e))) ≤
      Mirror.fee t K v e.1 (tip e) + (2/K)*b^2 := by
  have h (x : ℝ) : 2*b*x ≤ K/2*x^2 + (2/K)*b^2 ∧
      -2*b*x ≤ K/2*x^2 + (2/K)*b^2 := by
    constructor <;> field_simp <;> nlinarith only [sq_nonneg (K*x-2*b),sq_nonneg (K*x+2*b)]
  have hh := h (Mirror.qz v e.1 + Mirror.qz v (tip e))
  have hu := mul_nonneg ht (sq_nonneg (Mirror.px v e.1-Mirror.px v (tip e)))
  rw [Mirror.fee,Crown.sign]
  split <;> push_cast <;> linarith

theorem spatial (ho : 2 ∣ L+3) (ht : 0 ≤ t) (hk : 0 < K) (b : Edge L → ℝ) :
    Cap t K (force ho b) 0 (2/K * ∑ e, (b e)^2) := by
  intro v hv
  have he := Mirror.gaussian ht hk.le (even_iff_two_dvd.mpr ho) hv
  have hc := sum_le_sum (s:=univ) (fun e _ => charge_fee ho ht hk v e (b e))
  rw [sum_add_distrib,← Finset.mul_sum,← force_value] at hc
  have ha : ∑ e : Edge L, Mirror.fee t K v e.1 (tip e) =
      Mirror.total (Mirror.fee t K) v := by
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [ha] at hc
  rw [drift,conjugate_zero,Crown.evolution_eq,ev_add,ev_neg,Complex.add_re,Complex.neg_re,top]
  unfold energy at he
  linarith only [he,hc]

end XY.Square.Frost
