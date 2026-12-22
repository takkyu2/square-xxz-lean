module

public import XXZ.CanalPremium

/-!
# The field, bond tilt and boundary terms in the generating operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (d : Frame L) {ψ : Wave (Site L)}

def premiumCost (t K : ℝ) (b : Edge L → ℝ) :=
  ∑ m : Record L, Crown.rate t K m * (b m.1)^2

theorem primary_bound (ht : 0 < t) (hk : 2*t < K) (b : Edge L → ℝ)
    (hf : ∀ e σ, e ∉ walls σ → |d.f e σ - d.f e (switch e σ)| ≤ b e)
    (hb : ∀ e, b e ≤ 1) (hv : XY.mass ψ = 1) :
    (ev ψ (primary d t K)).re ≤
      (ev ψ (Crown.evolution t K L)).re + premiumCost t K b := by
  simp only [primary,Crown.evolution,premiumCost,ev_sum,ev_smul,Complex.re_sum,
    Complex.re_ofReal_mul,← sum_add_distrib,← mul_add]
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (premium d b hf hb m hv) (Crown.rate_pos ht hk m).le

def engine (t K : ℝ) := Frost.diag d.V + (primary d t K + excess d t K)

def Stable (t K a : ℝ) :=
  ∀ v, XY.mass v = 1 → (ev v (engine d t K)).re ≤ Frost.top t K L + a

theorem stable (ht : 0 < t) (hk : 2*t < K) (b : Edge L → ℝ)
    (hf : ∀ e σ, e ∉ walls σ → |d.f e σ - d.f e (switch e σ)| ≤ b e)
    (hb : ∀ e, b e ≤ 1) (hc : Cap t K d.V 0 c)
    (hg : c + premiumCost t K b + toll d t K ≤ a) : Stable d t K a := by
  intro ψ hv
  have h := hc ψ hv
  rw [drift,conjugate_zero,ev_add,Complex.add_re] at h
  simp only [engine,ev_add,Complex.add_re]
  linarith only [h,hg,primary_bound d ht hk b hf hb hv,excess_bound d ht hk hv]

end XY.Square.Canal
