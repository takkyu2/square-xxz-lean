module

public import XXZ.TideClock

/-!
# First passage has no overshoot in the lifted coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : ℕ}

structure Run (n B : ℕ) (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) (l : ℕ) : Prop where
  flee : hits n B (drift ho u z l)
  prior : ∀ i < l, ¬hits n B (drift ho u z i)

theorem Run.positive (h : Run n B ho u z l) (hn : 0 < n) (hb : 0 < B) : 0 < l := by
  by_contra! hh
  obtain ⟨d,hd⟩ := h.flee
  rw [Nat.eq_zero_of_le_zero hh,drift_zero,Pi.zero_apply,abs_zero] at hd
  exact not_lt.mpr hd (norm_pos hn hb d)

theorem Run.stay (h : Run n B ho u z l) {i} (hi : i ≤ l) :
    box n B (drift ho u z i) := by
  intro d
  cases i with
  | zero => rw [drift_zero,Pi.zero_apply,abs_zero]; exact norm_nonneg ..
  | succ i =>
    have he : |drift ho u z i d| < normBound n B d := lt_of_not_ge (fun hs => h.prior i hi ⟨d,hs⟩)
    rw [drift_succ,Pi.add_apply]
    exact (abs_add_le ..).trans (by have := (hop ho u (visit ho u z i)).small d; omega)

theorem Run.local (h : Run n B ho u z l) (hp : Sleet.Fits p n B) {i} (hi : i ≤ l) :
    Region.Close p (loc p z) (loc p (visit ho u z i)) := by
  simpa only [shifted] using close_bound hp (h.stay hi) z

end XY.Square.Tide
