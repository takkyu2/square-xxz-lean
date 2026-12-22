module

public import XXZ.RadiusFlat

/-!
# A bound at arbitrary fixed tilts, uniform over every allowed separation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}
variable {l : Path p} {w : Index → Cell} {R : ℕ → ℕ}

theorem limit_cap (l : Path p) (w : Index → Cell) : 2 * magnetization p ≤ 4 := by
  rw [← limit_zero l w]
  apply le_of_tendsto (limit_tends l w 0)
  filter_upwards with i
  rw [probe_eq (l.zone i) (l.pos i)]
  simpa using Aim.value_bound (l.zone i) (inv_nonneg.mpr (l.pos i).le)
    (Aim.pins 0 (w i) (l.L i) 0) 0


theorem budget_test (hp : Domain p) (m : ℕ) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q L s n, Admissible p q L m s n ε →
      ∀ v, Reach.span v ≤ n → probe q s L v t < 5 := by
  by_contra! h
  choose z L s R hr w hw ha using fun j => h (tolerance m j) (tol_pos m j)
  have h₂ : Tendsto (fun i => budget m (s i) (R i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (pow_nonneg (hr i).pos.le _).trans (budget_lower (hr i).pos _ _))
      (fun i => (hr i).price.le) (tol_limit m)
  obtain ⟨l,e₁,e₂,e₃,_⟩ := make_path hp hr
  subst s z L
  have hh := ge_of_tendsto (limit_tends l w t) (Eventually.of_forall ha)
  rw [flat h₂ hw] at hh
  linarith [limit_cap l w]

end XY.Square.Radius
