module

public import XXZ.ColorSheet

/-!
# Exact charge for the optical test and the chosen order threshold
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Bands.Ledger Bands.Factor

variable {u v : ℤ} {G : Sheet}

def dues : ℤ := 150000 * Spins.common * (unitPrice:ℤ)

def fixedDues (A : Test) : ℤ :=
  50 * (3000-A.z) * A.result.2 + 150000 * 30000000 * Spins.common +
    3 * Spins.common * (unitPrice:ℤ) + 75 * Ledger.origin A.weights * Spins.common

def rollingDues (A : Test) : ℤ := 50 * A.z * A.result.2

theorem dues_pos : (0:ℝ) < dues := by
  exact_mod_cast (show 0 < dues by unfold dues; have := common_pos; unfold unitPrice; positivity)

theorem dues_eq (A : Test) (hk : 0 < K) :
    A.cost K + A.atom/2000 =
      ((fixedDues A:ℝ) + (rollingDues A:ℝ)/K) / (dues:ℝ) := by
  have hn := dues_pos
  have hc : (0:ℝ) < Spins.common := by exact_mod_cast common_pos
  have hp := unit_pos
  rw [eq_div_iff hn.ne',Test.cost,Test.atom,strength_eq]
  unfold fixedDues rollingDues chargeAt mix dues
  push_cast
  field_simp
  ring

def covered (A : Test) (u v : ℤ) :=
  decide (amountScale * fixedDues A ≤ u * dues) &&
  decide (amountScale * rollingDues A ≤ v * dues) && decide (0 ≤ v) && decide (0 < Ledger.origin A.weights)

theorem amount_pos : (0:ℝ) < amountScale := by norm_num [amountScale]

theorem covered_ok (h : covered A u v) (hk : 0 < K) :
    (amountScale:ℝ) * (A.cost K + A.atom/2000) ≤ (u:ℝ)+(v:ℝ)/K := by
  simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (amountScale:ℝ)*fixedDues A ≤ (u:ℝ)*dues := by exact_mod_cast h.1.1.1
  have hb : (amountScale:ℝ)*rollingDues A ≤ (v:ℝ)*dues := by exact_mod_cast h.1.1.2
  rw [dues_eq A hk,← mul_div_assoc,div_le_iff₀ dues_pos,mul_add,add_mul,← mul_div_assoc,
    div_mul_eq_mul_div]
  exact add_le_add ha (div_le_div_of_nonneg_right hb hk.le)

theorem covered_pos (h : covered A u v) : 0 < A.atom ∧ 0 ≤ v := by
  simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Test.atom,strength_eq]
  exact ⟨div_pos (by exact_mod_cast h.2) unit_pos,h.1.2⟩

end XY.Square.Dots.Prism
