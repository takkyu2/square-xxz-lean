module

public import XXZ.PrismAllowance

/-!
# A quantitative two-sided interval from a single spectral witness
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Ledger Bands.Spins Bands.Factor

variable {D : Index} {C T : Chart} {M : Moments} {a b : ℝ} {r s : ℤ} {v : Cell}

variable {q : Bool} {l : List Item} {f : ℕ → ℤ}

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem window (h : Library D l) (hc : checks costTest (Ledger.unroll bill.1) 0 0 l f)
    (hb : 1005 * (changeCost f l:ℤ) ≤ 3800 * scaleNet)
    (hs : SingletBound) (hv : |K-1| ≤ 1/4200) (hq : mainAxis q (1/2) K) :
    Detected (1/2) K (mainWeight q) (1/2000) := by
  have hp : 1/3 ≤ K := by linarith only [hv,neg_le_abs (K-1)]
  have hm : K ≤ 1.001 := by linarith only [hv,le_abs_self (K-1)]
  have hk : 0 < K := by linarith
  have hh := quote (hK:=hk) hp (by linarith) (by norm_num : (1/3:ℝ) ∈ Set.Icc (0:ℝ) 1)
    hq (quiet _ _ _) Ledger.Singlet.backs Ledger.Singlet.normalization Ledger.Singlet.bound 0 0
  apply hh.detect_strict Ledger.Singlet.normalization
  filter_upwards [h.stable hc hb,marginal hs hk] with w ha he ht hw
  have hr : ratio w = K := by rw [ratio,ht,hw]; ring
  rw [income,hr,show corner (channel w K (1/3)) 0 0 = 0 by simp [corner],sub_zero]
  have h1 : strength (program Ledger.Singlet.coefficients) ≤ 1 := by
    rw [← Rays.base_strength _ Ledger.Singlet.w2 Ledger.Singlet.w4]
    exact Atlas.singlet_strength
  change 1/2000 * _ ≤ margin costTest (Ledger.unroll bill.1) (channel w K (1/3)) -
    chargeAt bill (1-1/3+(1/3)/K)
  linarith only [ha K hk.le hm,he ht hw,allowance hv,hv,h1]

theorem interval (h : Library D l) (hc : checks costTest (Ledger.unroll bill.1) 0 0 l f)
    (hb : 1005 * (changeCost f l:ℤ) ≤ 3800 * scaleNet)
    (hs : SingletBound) (ht : 0 < t) (hv : |delta t K-1| ≤ 1/4200)
    {ω : State} (hw : Minimizes t K (2*K) ω) :
    (if K ≤ 2*t then (2:ℝ)*(1/2000) else 0) + (if 2*t ≤ K then 1/2000 else 0) ≤
      condensate ω + bz ω := by
  have hp : 0 < delta t K := by linarith only [hv,neg_le_abs (delta t K-1)]
  have hk : 0 < K := (div_pos_iff_of_pos_right (show 0 < J t by unfold J;positivity)).mp hp
  rcases le_total (delta t K) 1 with h'|h'
  · have hh : mainAxis false (1/2) (delta t K) := by simpa [mainAxis] using h'
    exact Detected.physical ht hk (window h hc hb hs hv hh) (main_mem _) hw
  have hh : mainAxis true (1/2) (delta t K) := by simpa [mainAxis] using h'
  exact Detected.physical ht hk (window h hc hb hs hv hh) (main_mem _) hw

end XY.Square.Dots.Prism
