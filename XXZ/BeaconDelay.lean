module

public import XXZ.BeaconEntry

/-!
# A uniform bound on the delayed two-site insertion for each fixed window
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

def span (k : ℕ) := (2:ℝ)^(2*k^10)
theorem span_pos (k : ℕ) : 0 < span k := by unfold span; positivity

theorem ready (ht : 0 < t) :
    ∀ᶠ k in atTop, ∀ u : ℝ, span k ≤ u → 1/(u+u) ≤ allowance k*t := by
  filter_upwards [big,down_limit.eventually (ge_mem_nhds ht)] with k hd hk u hu
  have hc := (span_pos k).trans_le hu
  apply (one_div_le_one_div_of_le (span_pos k) (hu.trans (by linarith))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (show 0 ≤ allowance k from (down_pos _).le))
  rw [one_div,allowance,down_mul]
  have h := hd.thin
  have h₂ := hd.many
  have h₃ := hd.larger
  exact down_mono (by omega)

theorem lag_small (hg : PureField g) (hz : Zone t K) (hu : 0 < u)
    (hc : 1/(u+u) ≤ allowance k*t)
    (h : ∀ w, mass w ≤ 1 → (ev w g.H).re ≤ allowance k*t →
      ‖br w (wave g x)‖ ≤ down (8*k^6)) :
    mass (delayed g x u) ≤ 2*down (8*k^6) := by
  have hh : 0 < u+u := by positivity
  have he := delayed_cost hg hz hh x
  rw [div_eq_mul_inv] at hc he
  have hm := delayed_len hg hz hh.le x
  have h₁ : ‖((1/2:ℝ):ℂ)‖ = 1/2 := by rw [Complex.norm_real,Real.norm_eq_abs]; norm_num
  have hv := h (((1/2:ℝ):ℂ) • delayed g x (u+u))
    (by rw [mass_smul,h₁,← len_sq]; nlinarith only [hm,len_nn (delayed g x (u+u))])
    (by rw [ev_scale,Complex.smul_re,smul_eq_mul,h₁]; linarith only [he,hc])
  rw [smul_br,norm_mul,Complex.norm_conj,h₁] at hv
  rw [decay_sq]
  exact (Complex.re_le_norm _).trans (by linarith only [hv])

theorem at_window (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω)
    (hs : ∀ i, PureField (σ.p i)) :
    ∀ᶠ k in atTop, ∀ u, span k ≤ u → ∀ᶠ i in atTop, ∀ j : Site (Azimuth.size k),
      len (delayed (σ.p i) (liftSite (Azimuth.size k) j) u) ≤ rate k := by
  have hz : Zone t K := Drive.zone_of hp.1
  filter_upwards [big,ready hz.pos,light hp] with k hd hc hl u hu
  have hu' := (span_pos k).trans_le hu
  obtain ⟨η,hη,τ,hτ⟩ := witness (K:=K) (μ:=μ)
    (Test:=fun _ h E ψ => Light ψ t K μ h E k) hz.pos (hl.self_of_nhds hz)
  have hτ' : ∀ i, PureField (τ.p i) := fun i => by
    obtain ⟨E,hH,hg,-⟩ := hτ i
    exact ⟨_,hH,hg⟩
  have hr : 2*down (8*k^6) < rate k ^ 2 := by
    have h₀ := hd.high
    have h₁ := hd.many
    rw [rate,down_pow]
    exact lt_of_lt_of_le (show 2*down (8*k^6) < 4*down (8*k^6) by
      linarith only [down_pos (8*k^6)]) (spend (n:=2) (by norm_num) (by omega))
  apply eventually_all.mpr
  intro j
  have hm (i) : mass (delayed (τ.p i) (liftSite (Azimuth.size k) j) u) ≤ 2*down (8*k^6) := by
    obtain ⟨E,hH,hg,hh⟩ := hτ i
    apply lag_small (hτ' i) hz hu' (hc u hu)
    rw [hH]
    exact hh _ (Bootstrap.origin _ _ (by unfold sideN; positivity)) _
      (fits_patch hd.two le_rfl _ j)
  filter_upwards [transfer hz (Drive.agree_of hp.1) hw hη hs hτ' hu'.le hm hr]
    with i hi
  exact Real.sqrt_le_iff.mpr ⟨(down_pos _).le,hi⟩

end XY.Square.Beacon
