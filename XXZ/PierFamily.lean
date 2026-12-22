module

public import XXZ.PierSup

/-!
# Uniformity of the logarithmic norm estimate on compact parameter spaces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
local notation "𝓑" => C(Ω, Op X)

theorem uniform_exp {f : ℝ → 𝓑} {A : 𝓑} (hf : HasDerivAt f A 0) (hf₀ : f 0 = 1)
    (ha : ∀ j, (A j).IsHermitian) (hb : ∀ j v, XY.mass v = 1 → (ev v (A j)).re ≤ a)
    (hc : a < c) :
    ∀ᶠ n in atTop, ∀ j, ‖f (dt n) j‖ ≤ Real.exp (dt n*c) := by
  let +nondep : NormedAlgebra ℚ 𝓑 := .restrictScalars ℚ ℝ 𝓑
  let g := fun x : ℝ => exp (x • A)
  have hg : HasDerivAt g A 0 := by
    have h := hasDerivAt_exp_smul_const A (0:ℝ)
    rw [zero_smul ℝ A,exp_zero,one_mul] at h
    exact h
  have h := (compare hf hg hf₀ (by unfold g; rw [zero_smul ℝ A,exp_zero])).eventually_lt
    (exp_gap a c) (sub_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  intro j
  have he : ‖g (dt n) j‖ ≤ Real.exp (dt n*a) := by
    rw [show g (dt n) j = exp (dt n • A j) from exp_at (dt n • A) j]
    simpa only [Complex.coe_smul] using Ray.exp_norm (ha j) (hb j)
      (show 0 ≤ dt n by unfold dt; positivity)
  have hd := (mul_lt_mul_iff_right₀ (show 0 < (n:ℝ) by positivity)).mp hn
  have ht : ‖f (dt n) j - g (dt n) j‖ ≤ ‖f (dt n)-g (dt n)‖ :=
    (f (dt n) - g (dt n)).norm_coe_le_norm j
  linarith [norm_le_norm_sub_add (f (dt n) j) (g (dt n) j)]

end XY.Square.Pier
