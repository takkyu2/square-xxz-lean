module

public import XXZ.PinPeak

/-!
# Exact finite monotonicity by taking large imaginary time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

structure Base (T : Op X) : Prop where
  herm : T.IsHermitian
  ready : Ready T
  flat : peak T = 0

theorem Base.nonpos (ht : Base T) {ψ} (hψ : mass ψ = 1) :
    (ev ψ T).re ≤ 0 := ((peak_spec ht.herm).1 _ hψ).trans_eq ht.flat

theorem Base.zero (ht : Base T) : ∃ ψ, mass ψ = 1 ∧ (ev ψ T).re = 0 := by
  simpa only [ht.flat] using (peak_spec ht.herm).2

theorem Probe.scale (ha : Probe A a) (hs : 0 ≤ s) : Probe ((s:ℂ) • A) (s*a) := by
  refine ⟨mul_nonneg hs ha.nn,herm_scaled ha.herm _,?_,?_,?_⟩
  · intro ψ hψ
    rw [ev_smul,Complex.re_ofReal_mul,abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (ha.size _ hψ) hs
  · intro z hz
    rw [smul_smul]
    exact ha.ready (by simpa using mul_nonneg hz hs)
  intro φ C r h hr
  rw [Complex.coe_smul,smul_smul]
  exact ha.push h (mul_nonneg hr hs)

theorem Probe.plain (ha : Probe A a) : Ready A := by
  simpa using ha.ready (show 0 ≤ (1:ℂ).re by simp)

theorem Probe.peak (ha : Probe A a) (ht : T.IsHermitian) (hr : Ready T) :
    Pin.peak T ≤ Pin.peak (T + A) := by
  obtain ⟨φ,C,h⟩ := meter X
  by_contra! hn
  obtain ⟨β,hβ,hb⟩ : ∃ β : ℝ, 0 < β ∧ 2*C < β*(Pin.peak T - Pin.peak (T+A)) := by
    obtain ⟨β,hβ,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (eventually_gt_atTop (2*C/(Pin.peak T-Pin.peak (T+A))))).exists
    exact ⟨β,hβ,(div_lt_iff₀ (sub_pos.mpr hn)).mp hb⟩
  have hh := (ha.push h hβ.le).inc (hr.scale hβ.le)
  rw [← smul_add,← Complex.coe_smul,← Complex.coe_smul] at hh
  have hu := Real.exp_le_exp.mp (((h.lower (herm_scaled ht _)).trans hh).trans (h.upper _))
  rw [peak_scaled ht hβ.le,peak_scaled (ht.add ha.herm) hβ.le] at hu
  linarith only [hu,hb]

end XY.Square.Pin
