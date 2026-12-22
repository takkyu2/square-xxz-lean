module

public import XXZ.BeaconHeat

/-!
# A common sequence of thresholds for equal-time and positive-time decay
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

open XY.Square.Near

def threshold (k : ℕ) := (2:ℝ)^(8*k^10)

theorem high : Tendsto threshold atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (f:=fun n : ℕ => 8*n^10)
  exact tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : n ≤ n^10 := le_self_pow₀ hn (by decide)
    change n ≤ 8*n^10; omega) tendsto_id

theorem span_high : Tendsto span atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (f:=fun n : ℕ => 2*n^10)
  exact tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : n ≤ n^10 := le_self_pow₀ hn (by decide)
    change n ≤ 2*n^10; omega) tendsto_id

theorem fits (h : D+2 ≤ span k) :
    D*span k^3 + span k + 1 ≤ threshold k := by
  have he : threshold k = span k * span k^3 := by
    rw [threshold,span,← pow_mul,← pow_add]; congr 1; omega
  have hu : 1 ≤ span k := one_le_pow₀ (by norm_num)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ span k^3),
    le_self_pow₀ hu (by decide : 3 ≠ (0:ℕ)),hu]

theorem spatial (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ) :
    ∀ᶠ k in atTop, ∀ x : Cell, threshold k ≤ ‖x‖ →
      ‖spatialW ω x‖ ≤ XY.Square.Near.price t K μ (106/M t K μ)*rate k := by
  have hz : Zone t K := Drive.zone_of hp.1
  obtain ⟨F,hF⟩ := XY.Square.Near.table hz hw hm
  filter_upwards [big,span_high.eventually (eventually_ge_atTop (speed t K μ+2)),
    lag hp hw hm] with k hk hf ht x hx
  have hu : 1 ≤ span k := one_le_pow₀ (by norm_num)
  apply (XY.Square.Near.bridge hz hw hm hF hu x ((fits hf).trans hx)).trans
  have he : (span k)⁻¹ ≤ rate k := by
    have h₁ := hk.thin
    have h₂ := hk.larger
    exact down_mono (by omega)
  have ha := XY.Square.Near.positive t K μ
  have hl := ht F hF _ le_rfl
  rw [XY.Square.Near.price,div_eq_mul_inv (361+16*magnitude t K μ)]
  linarith only [hl,mul_le_mul_of_nonneg_left he (show 0 ≤ 361+16*magnitude t K μ by positivity)]

theorem temporal (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ) :
    ∀ᶠ k in atTop, ∀ F, Euclidean t K μ ω F → ∀ s, threshold k ≤ s →
      ‖temporalW F s‖ ≤ XY.Square.Near.price t K μ (106/M t K μ)*rate k := by
  filter_upwards [lag hp hw hm] with k hk F hF s hs
  have hh : span k ≤ threshold k := pow_le_pow_right₀ (by norm_num) (by omega)
  apply (hk F hF _ (hh.trans hs)).trans
  apply mul_le_mul_of_nonneg_right _ (down_pos _).le
  have h : 0 < M t K μ := hp.2
  unfold XY.Square.Near.price
  linarith only [XY.Square.Near.positive t K μ,show 0 < 106/M t K μ by positivity]

end XY.Square.Beacon
