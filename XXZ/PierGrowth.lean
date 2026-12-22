module

public import XXZ.PierSlope

/-!
# Growth estimates with continuously varying real coefficients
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

theorem family (F : Ω → Frame L)
    (hd : Continuous fun j => Frost.diag (F j).V)
    (hp : Continuous fun j => primary (F j) t K + excess (F j) t K)
    (hs : ∀ j, Stable (F j) t K a) (hb : 0 < β) (he : 0 < c) :
    ∀ᶠ n in atTop, ∀ j, ‖operator (F j) t K (dt n * β)‖ ≤
      Real.exp (dt n * β * (Frost.top t K L + a + c)) := by
  let V : C(Ω, Op (Site L)) := ⟨_,hd⟩
  let W : C(Ω, Op (Site L)) := ⟨_,hp⟩
  have h (j) (v : Wave (Site L)) (hv : XY.mass v = 1) :
      (ev v ((β • V + β • W) j)).re ≤ β*(Frost.top t K L+a) := by
    change (ev v (β • V j + β • W j)).re ≤ _
    rw [← smul_add,← Complex.coe_smul,ev_smul,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hs j v hv) hb.le
  filter_upwards [uniform_norm (diff (β • V) (β • W)) (flat _ _) h
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) hb)] with n hn
  intro j
  have hh := hn j
  rw [tilted,ContinuousMap.mul_apply,exp_at,ContinuousMap.add_apply,ContinuousMap.one_apply,
    smul_smul,smul_smul,← mul_assoc] at hh
  simpa only [operator,V,W,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
    Complex.coe_smul] using hh

end XY.Square.Pier
