module

public import XXZ.PrismSensitivity
public import XXZ.PrismPressure
public import XXZ.AtlasEnergy

/-!
# A uniform estimate for a fixed spectral test around isotropy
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

theorem Library.stable {l : List Item} {f : ℕ → ℤ}
    (h : Library D l) (hc : checks C T 0 0 l f)
    (hb : 1005 * (changeCost f l:ℤ) ≤ 3800 * scaleNet) :
    ∀ᶠ w in large, ∀ d, 0 ≤ d → d ≤ 1.001 →
      margin C T (Spins.profile w) - 3.8*|d-1| ≤ margin C T (channel w d (1/3)) := by
  have hh : (1005:ℝ) * changeCost f l ≤ 3800 * scaleNet := by exact_mod_cast hb
  have hn : (0:ℝ) < scaleNet := by norm_num [scaleNet]
  have hm : mix 1000 = 1/3 := by norm_num [mix]
  have hz (V : Moments) : net C T 0 0 V = margin C T V := by simp [net,corner,fraction]
  filter_upwards [h.control f,h.change hc 1000] with w h1 h2 d hd hu
  have he := neg_le_of_abs_le (h1 d hd hu)
  rw [h2,hm,hz,hz] at he
  apply le_of_mul_le_mul_left _ hn
  linarith only [he,mul_le_mul_of_nonneg_right hh (abs_nonneg (d-1))]

theorem zBound (w : World) : |zBond w| ≤ 1/4 := by
  have he : vertical w 0 (step false) =
      run w [(0,.z),(step false,.z)] := by simp [vertical,zz,run,ink]
  rw [zBond,he,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (run_norm _ _)) (by norm_num)

theorem anchor (hk : 0 < K) :
    ∀ᶠ w in large, w.t=1/2 → w.K=K →
      0.33438926 - 0.407 * |K-1| ≤ target w := by
  have h : 2*(0.17777434 + 0.15661492*K) <
      pressure (1/2) K (2*K) - K/2 := by
    linarith only [hk,SquareBand.Input.Plane.line (by norm_num : (0:ℝ) ≤ 1/2) hk.le]
  filter_upwards [lower h] with w he ht hw
  specialize he ht hw
  rw [pressureTest,ratio,ht,hw,show (2:ℝ)*(1/2)=1 by norm_num,div_one] at he
  have hb : (K-1)*zBond w ≤ |K-1| * (1/4) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (zBound w) (abs_nonneg _)
  linarith only [he,hb,neg_le_abs (K-1),abs_nonneg (K-1)]

end XY.Square.Dots.Prism
