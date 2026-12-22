module

public import XXZ.WeldEmpty

/-!
# Padding forbidden column patterns by zero matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

variable (b : α → ℕ → ℤ) (g : p.Ready)

def erase (x : α) := if p.R x = 0 then (0 : ℕ → ℤ) else b x

omit [DecidableEq I] in
theorem retain : ∀ x, p.R x ≠ 0 → b x = p.erase b x :=
  fun x h => by simp [erase,h]

structure Allowed (p : Bundle α I) (b : α → ℕ → ℤ) (h : ℕ) : Prop where
  digit : ∀ x i, b x i = 0 ∨ b x i = 1
  cut : ∀ x i, h < i → b x i = 0
  hard : ∀ x, p.R x ≠ 0 → ∀ i, b x i = 0 ∨ b x (i+1) = 0
  side : ∀ x y, p.M x y ≠ 0 → ∀ i, b x i = 0 ∨ b y i = 0

variable {h : ℕ} (H : p.Allowed b h)

include H in
theorem erased : Upright (p.erase b) h := by
  constructor
  · intro x i
    by_cases he : p.R x = 0
    · simp [erase,he]
    rw [← p.retain b x he]
    exact H.digit x i
  · intro x i hi
    simp [erase,apply_ite (fun u : ℕ → ℤ => u i),H.cut x i hi]
  intro x i
  by_cases he : p.R x = 0
  · simp [erase,he]
  rw [← p.retain b x he]
  exact H.hard x he i

include H in
omit [DecidableEq I] in
theorem cleared : ∀ x y, p.M x y ≠ 0 → ∀ i, p.erase b x i = 0 ∨ p.erase b y i = 0 := by
  intro x y he i
  rcases H.side x y he i with hx|hy
  · left; unfold erase; split <;> simp [hx]
  right; unfold erase; split <;> simp [hy]

include H g in
theorem padded (hh : 2 ≤ h) {e c : ℝ} (L : p.Ledger b h e)
    (gain : c * (h * p.Z / 2 - p.population b h) < e) : c < Csquare := by
  have hr : p.Earns (p.erase b) g h e := by
    intro m i
    rw [← p.ignored b _ g (p.retain b)]
    exact p.earned b g H.digit hh L m i
  refine p.beats _ g hh (p.erased b H) (p.cleared b H) hr ?_
  simpa only [population,← p.counted b _ (p.retain b)] using gain

include g in
theorem height_nine (ha : p.Allowed b 8) (hz : p.Z ≤ 1.00000006)
    (hq : 1.91625787 ≤ p.population b 8) (L : p.Ledger b 8 2.6535044) :
    1.273432 < Csquare := by
  refine p.padded b g ha (by decide) L ?_
  norm_num
  linarith

end Bundle

end XY.Square.Weld
