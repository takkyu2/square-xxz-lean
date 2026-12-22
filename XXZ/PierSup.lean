module

public import XXZ.ShoalMask

/-!
# A uniform first order comparison in the supremum norm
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

theorem compare {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : ℝ → 𝔸} {A : 𝔸} (hf : HasDerivAt f A 0)
    (hg : HasDerivAt g A 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) * ‖f (dt n)-g (dt n)‖) atTop (𝓝 0) := by
  have ht := ((first_order hf hf₀).sub (first_order hg hg₀)).norm
  simpa only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (Nat.cast_nonneg _),sub_self,norm_zero] using ht

theorem exp_at (A : 𝓑) (j : Ω) : exp A j = exp (A j) := by
  let +nondep : NormedAlgebra ℚ 𝓑 := .restrictScalars ℚ ℝ 𝓑
  let h : 𝓑 →+* Op X :=
    ⟨⟨⟨fun B => B j,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
  exact map_exp h (show Continuous (fun B : 𝓑 => B j) by fun_prop) A

end XY.Square.Pier
