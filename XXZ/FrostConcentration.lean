module

public import XXZ.FrostTails

/-!
# Local-square concentration with an exponent linear in the excess exchange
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

variable {κ r : ℝ}

def Near (ho : 2 ∣ L+3) (R : ℕ) (r ε : ℝ) [NeZero n] (v : Crown.Film L n) :=
  |meanSq ho R v - r^2| < 4*ε

theorem concentration (h : Cusp.Base t κ r) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ K, Cusp.Band t κ δ K →
    ∀ᶠ L : ℕ in atTop, ∀ (ho : 2 ∣ L+3) (β : ℝ), 0 < β → 1 ≤ β * (δ*(K-2*t)*ε) →
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Facet.event (law t K β n) (fun v => ¬Near ho R r ε v) ≤
        2 * (Crown.moment t K 0 β L * Real.exp (-(β*volume L * (δ*(K-2*t)*ε)))) := by
  filter_upwards [tilt h he] with R hR
  obtain ⟨δ,hd,hu,hh⟩ := hR
  refine ⟨δ,hd,hu,fun K hk => ?_⟩
  filter_upwards [hh K hk] with L hL
  intro ho β hb hl
  let y := δ*(K-2*t)
  have hy : 0 < y := mul_pos hd (sub_pos.mpr hk.1)
  have hp := upper_tail h.pos hk.1 hb he ho
    (hL ho y (abs_of_pos hy).le) (by rwa [abs_of_pos hy]) (by rwa [abs_of_pos hy])
  have hn := upper_tail h.pos hk.1 hb he ho (hL ho (-y) (by rw [abs_neg,abs_of_pos hy]))
    (by rwa [abs_neg,abs_of_pos hy]) (by rwa [abs_neg,abs_of_pos hy])
  filter_upwards [hp,hn] with m hu hd
  intro _
  have hw : ∀ v : Crown.Film L m, 0 ≤ law t K β m v := Facet.cycle_nn h.pos hk.1 (dtpos hb m).le
  let P := fun v : Crown.Film L m => 4*ε ≤ meanSq ho R v - r^2
  let Q := fun v : Crown.Film L m => 4*ε ≤ -(meanSq ho R v - r^2)
  have hs : ∀ v : Crown.Film L m, ¬Near ho R r ε v → P v ∨ Q v := by
    intro v hv
    exact le_abs.mp (not_lt.mp hv)
  refine (Facet.event_mono hw hs).trans ((Facet.event_union hw P Q).trans ?_)
  simp only [abs_neg,abs_of_pos hy] at hu hd
  rw [two_mul]
  refine add_le_add (hu P ?_) (hd Q ?_)
  · intro v hv
    exact (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hv hy.le)
  intro v hv
  rw [neg_mul,← mul_neg,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv hy.le

end XY.Square.Frost
