module

public import XXZ.DriveTrigger

/-!
# Uniform order estimates supplied by one moving trial at the tested energy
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

theorem moving_raised (ho : p ∈ Drive.regular) (m : ℕ) (he : 0 < ε) :
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧
      ∀ q L (s : ℝ) (R : ℕ), 0 < s → s ≤ 1 → R₀ ≤ R → R ≤ L →
      s^(m+1)*(R+3:ℝ) < δ → Radius.Frame p q (s^14) δ L →
      ∀ v : Wave (Site L), mass v = 1 → Faint.cost q v ≤ s^14 →
        |window (inBox L v) (square R) - magnetization p^2/4| < ε := by
  by_contra! h
  choose δ hd hc using fun j => lifted ho m (stepSize_pos j)
  let r (j : ℕ) := min (δ j) (Radius.tolerance m j)
  have h₀ (j) : 0 < r j := lt_min (hd _) (Radius.tol_pos ..)
  choose q L s R hs h₁ hr hl hb hf v hv hv' hw using fun j => h (r j) j (h₀ j)
  have hz : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (hs j).le) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := (lt_min_iff.mp (hb j)).2
    have hx : s j^(m+1) ≤ s j^(m+1)*(R j+3:ℝ) :=
      le_mul_of_one_le_right (pow_pos (hs j) _).le (by linarith [(Nat.cast_nonneg (α:=ℝ) (R j))])
    exact le_of_not_gt fun h =>
      (hx.trans_lt hh).not_ge (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/(j+1:ℝ)) h.le _)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hη : Tendsto r atTop (𝓝 0) := squeeze_zero (fun j => (h₀ j).le)
    (fun _ => min_le_right ..) (Radius.tol_limit m)
  have hu : Tendsto q atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hf j).near.le) hη
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono hr tendsto_id
  let l : Road (U : Filter ℕ) p := ⟨L,q,(tendsto_atTop_mono hl hR).mono_left hU,hu.mono_left hU,
    Eventually.of_forall fun j => (hf j).zone⟩
  have hN : Scope l R := ⟨hR.mono_left hU,Eventually.of_forall hl⟩
  have hh (j) := hc j (hs j) (h₁ j) (R:=R j) (lt_min_iff.mp (hb j)).1
    ((hf j).relax (min_le_left ..) (pow_pos (hs j) _) le_rfl)
  obtain ⟨i,hi⟩ := (drivenAt ho.1.1 ho.1.2 hs (hz.mono_left hU) hN he
    (fun j => (stepSize_pos j).le) (stepSize_zero.mono_left hU) hh (hη.mono_left hU)
    (fun j => rotate_peak (pow_le_one₀ (hs j).le (h₁ j)) (pow_pos (hs j) _) (hf j).trial)
    (α:=v) hv hv').exists
  exact (hw i).not_gt hi

theorem moving (ho : p ∈ Drive.regular) (m : ℕ) (he : 0 < ε) :
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧
      ∀ q L (s : ℝ) (R : ℕ), 0 < s → s ≤ 1 → R₀ ≤ R → R ≤ L →
      s^(m+1)*(R+3:ℝ) < δ → Radius.Frame p q s δ L →
      ∀ v : Wave (Site L), mass v = 1 → Faint.cost q v ≤ s →
        |window (inBox L v) (square R) - magnetization p^2/4| < ε := by
  obtain ⟨δ,R₀,hδ,h⟩ := moving_raised ho (14*m+13) he
  refine ⟨δ,R₀,hδ,?_⟩
  intro q L s R hs hs' hR hL hh
  let u := s ^ ((↑(14:ℕ) : ℝ)⁻¹)
  have hu : u^14 = s := Real.rpow_inv_natCast_pow hs.le (by decide)
  have hx : u^(14*m+13+1)*(R+3:ℝ) < δ := by
    rw [show 14*m+13+1 = 14*(m+1) by omega,pow_mul,hu]
    exact hh
  have hv : u ≤ 1 := Real.rpow_le_one hs.le hs' (by positivity)
  have he' := h q L u R (Real.rpow_pos_of_pos hs _) hv hR hL hx
  rw [hu] at he'
  exact he'

end XY.Square.Drive
