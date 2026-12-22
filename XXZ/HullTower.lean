module

public import XXZ.HullLocal

/-!
# Refinements and divisibility for a fourth power grid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Hull

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail Mast
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {m e x y : ℝ} {g T : ℕ}

omit [NeZero N] in
theorem tower (hr : Sleet.Fits r n ((2^k)^4)) :
    ∃ q, Sleet.Fits q n ((2^k)^2) ∧ Nonempty (Tower (2*k) q r) ∧
      ∃ p, Sleet.Fits p n (2^k) ∧ Nonempty (Tower k p q) := by
  have he : ((2^k)^4:ℕ) = Dawn.scale ((2^k)^2) (2*k) := by rw [scale_even];ring
  rw [he] at hr
  obtain ⟨q,hq,h⟩ := Tower.refine_layout hr
  refine ⟨q,hq,h,?_⟩
  rw [show (2^k)^2 = Dawn.scale (2^k) k by rw [Dawn.scale,sq]] at hq
  exact Tower.refine_layout hq

theorem sizes (hk : 30 ≤ k) :
    Even (2^k:ℕ) ∧ 2 ≤ ((2^k:ℕ):ℝ) ∧ ∃ z : ℕ, (2^k)^2 = 8*z := by
  have hh : 2 ∣ (2^k:ℕ) := dvd_pow_self _ (by omega)
  refine ⟨even_iff_two_dvd.mpr hh,?_,?_⟩
  · exact_mod_cast (le_self_pow₀ (by decide : (1:ℕ) ≤ 2) (by omega : k ≠ 0))
  exact show (2:ℕ)^3 ∣ (2^k)^2 from by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)

end XY.Square.Hull
