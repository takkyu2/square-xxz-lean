module

public import XXZ.BootImprove

/-!
# Iteration with a fixed transverse seed, uniform in the box, field and couplings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

theorem powers_shape (hD : 1 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C)
    (k : ℕ) (hk : 4 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {t K μ N} {q : Box t K μ}, Data D δ N q → Tile.Quiet q.v δ C (pad N) →
      Shape q.v A (k*2) (pad N) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨C,hc,fun _ h => h.spatial⟩
  | succ k hk ih =>
    obtain ⟨A,hA,hu⟩ := ih
    obtain ⟨B,hB,hv⟩ := shape_improve hk (A:=A) (by linarith) D hd hd' hc
    obtain ⟨W,hW,hw⟩ := shape_bridge ((k+1)*2) D B hD (by linarith)
    refine ⟨W,hW,?_⟩
    intro t K μ N q h hq
    apply hw h.pars h.pure h.bound _ h.space
    intro j hj
    rw [le_div_iff₀ (by positivity)]
    exact hv h hq (hu h hq) j _ le_rfl

theorem powers (hD : 1 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C) (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {t K μ N} {q : Box t K μ}, Data D δ N q → Tile.Quiet q.v δ C (pad N) →
      ∀ j : ℕ, 0 < j → ∀ u : ℝ, 2^j ≤ u → value q u * (j:ℝ)^d ≤ B := by
  obtain ⟨A,hA,hu⟩ := powers_shape hD hd hd' hc (4+d) (by omega)
  obtain ⟨B,hB,hv⟩ := shape_improve (k:=4+d) (by omega) (A:=A) (by linarith) D hd hd' hc
  refine ⟨B,hB,?_⟩
  intro t K μ N q h hq j hj u he
  have hh := (value_bounds h.pure h.pars.zone (le_trans (by positivity) he)).1
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j)
      (by omega : d ≤ (4+d+1)*2)) hh).trans (hv h hq (hu h hq) j u he)

end XY.Square.Bootstrap
