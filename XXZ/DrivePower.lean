module

public import XXZ.DriveUniform

/-!
# Uniform local order on polynomial scales in the open easy plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

def captures (p : Parameters) (ε s : ℝ) (R : ℕ) :=
  ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L ≤ s →
        |window (inBox L v) (square R) - magnetization p^2/4| < ε

theorem raised_power (ht : 0 < p.1) (hp : Band.Suitable p) (m : ℕ) (he : 0 < ε) :
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ R ≥ R₀,
      s^(m+1)*(R+3:ℝ) < δ → captures p ε (s^14) R := by
  by_contra! h
  choose δ hδ h₀ using fun j => coherent_road ht hp m (stepSize_pos j)
  choose s hs R hr hd hn using fun j =>
    h (min (δ j) (stepSize j ^ (m+1))) j (lt_min (hδ j) (pow_pos (stepSize_pos _) _))
  have hz : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (hs j).le) (fun j => ?_) stepSize_zero
    have hh := (lt_min_iff.mp (hd j)).2
    have hx : s j^(m+1) ≤ s j^(m+1)*(R j+3:ℝ) :=
      le_mul_of_one_le_right (pow_pos (hs j) _).le (by linarith [(Nat.cast_nonneg (α:=ℝ) (R j))])
    exact le_of_not_gt fun h =>
      (hx.trans_lt hh).not_ge (pow_le_pow_left₀ (stepSize_pos j).le h.le _)
  choose r N h₁ h₂ using fun j => h₀ j (s j) (hs j) (R j) (lt_min_iff.mp (hd j)).1
  unfold captures at hn
  push Not at hn
  choose q hq ht' hk L hL v hv hc hw using fun j =>
    hn j (min (r j) (stepSize j)) (max (N j) (R j)) (lt_min (h₁ j) (stepSize_pos _))
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hl (j) : R j ≤ L j := (max_le_iff.mp (hL j)).2
  have hu : Tendsto q atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (lt_min_iff.mp (hq j)).2.le) stepSize_zero
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono hr tendsto_id
  let l : Road (U : Filter ℕ) p := ⟨L,q,(tendsto_atTop_mono hl hR).mono_left hU,hu.mono_left hU,
    Eventually.of_forall fun j => ⟨ht' j,hk j⟩⟩
  have hh (j) := h₂ j _ (lt_min_iff.mp (hq j)).1 ⟨ht' j,hk j⟩ _ (max_le_iff.mp (hL j)).1
  have h₃ (j) : Faint.cost (q j) (v j) ≤ s j ^ 14 := by
    rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add]
    exact hc j
  have hN : Scope l R := ⟨hR.mono_left hU,Eventually.of_forall hl⟩
  obtain ⟨i,hi⟩ := (driven ht hp hs (hz.mono_left hU) hN he (fun j => (stepSize_pos j).le)
    (stepSize_zero.mono_left hU) (fun i => (hh i).1) (fun i => (hh i).2) hv h₃).exists
  exact (hw i).not_gt hi

theorem power :
    ∀ p : Parameters, 0 < p.1 → Band.Suitable p → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ R ≥ R₀, s^(m+1)*(R+3:ℝ) < δ →
      ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L ≤ s →
        |window (inBox L v) (square R) - magnetization p^2/4| < ε := by
  intro p ht hp m ε he
  obtain ⟨δ,R₀,hδ,h⟩ := raised_power ht hp (14*m+13) he
  refine ⟨δ,R₀,hδ,?_⟩
  intro s hs R hR hh
  let u := s ^ ((↑(14:ℕ) : ℝ)⁻¹)
  have hu : u^14 = s := Real.rpow_inv_natCast_pow hs.le (by decide)
  have hx : u^(14*m+13+1)*(R+3:ℝ) < δ := by
    rw [show 14*m+13+1 = 14*(m+1) by omega,pow_mul,hu]
    exact hh
  have he' := h u (Real.rpow_pos_of_pos hs _) R hR hx
  rw [hu] at he'
  exact he'

end XY.Square.Drive
