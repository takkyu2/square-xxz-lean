module

public import XXZ.FlakePass

/-!
# A common exponential rate for each comparison
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

variable {γ ε H A : ℝ}

theorem Scale.gain (f₀ : Factor C γ ε) (h : Scale γ ε H R u)
    (hb : 0 < β) (hh : 1 ≤ β*H) (ha : A*(R:ℝ)^3 ≤ β*volume L)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z)
    (hf : Cost w Z (price β L C (3*slope γ u R*R) + A)
      (fun x => β*volume L*slope γ u R*(|f x - g x| / 2))) :
    Alarm w Z (β*volume L*H) 1 (2*u) f g := by
  have hv := volume_pos L
  have hy := f₀.low h.pos h.side
  have hl (x : X) (hp : 2*u ≤ |f x-g x|) :
      β*volume L*slope γ u R*u ≤ β*volume L*slope γ u R*(|f x-g x| / 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  unfold Alarm
  rw [one_mul]
  exact (hf.tail hw _ hl).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.account f₀ hb hv hh ha)) hz)

end XY.Square.Sleet
