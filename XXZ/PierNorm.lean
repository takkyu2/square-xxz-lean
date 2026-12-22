module

public import XXZ.PierFamily

/-!
# An operator norm bound for the entire compact family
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

theorem uniform_norm {f : ℝ → 𝓑} {A : 𝓑} (hf : HasDerivAt f A 0)
    (hf₀ : f 0 = 1) (hb : ∀ j v, XY.mass v = 1 → (ev v (A j)).re ≤ a) (hc : a < c) :
    ∀ᶠ n in atTop, ∀ j, ‖f (dt n) j‖ ≤ Real.exp (dt n*c) := by
  have hh : HasDerivAt (fun x => star (f x) * f x) (star A + A) 0 := by
    simpa [hf₀] using! hf.star.mul hf
  have ha (j) : ((star A + A) j).IsHermitian := by
    simp [IsHermitian,star_eq_conjTranspose,add_comm]
  have he (j) (v : Wave X) (hv : XY.mass v = 1) :
      (ev v ((star A + A) j)).re ≤ 2*a := by
    rw [ContinuousMap.add_apply,ContinuousMap.star_apply,star_eq_conjTranspose,
      ev_add,ev_adjoint,Complex.add_re,Complex.conj_re]
    linarith [hb j v hv]
  filter_upwards [uniform_exp hh (by simp [hf₀]) ha he (show 2*a < 2*c by linarith)] with n hn
  intro j
  have h := hn j
  rw [ContinuousMap.mul_apply,ContinuousMap.star_apply,CStarRing.norm_star_mul_self,
    ← sq,show dt n*(2*c) = 2*(dt n*c) by ring,two_mul,Real.exp_add,← sq] at h
  exact le_of_sq_le_sq h (Real.exp_pos _).le

end XY.Square.Pier
