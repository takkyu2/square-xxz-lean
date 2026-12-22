module

public import XXZ.PinPush
public import XXZ.EnergyCross

/-!
# Nonnegative combinations of inhomogeneous transverse fields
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

theorem signed_ready (i : X) (b : Bool) : Ready (Complex.I • signed i b) := by
  intro r hr
  rw [smul_smul]
  cases b
  · apply destroy_gen
    simpa
  simp only [signed,ite_true,smul_neg,← neg_smul]
  apply create_gen
  simpa

theorem Meter.push (h : Meter φ C) (i : X) (b : Bool) (hs : 0 ≤ s) :
    Push φ (s • (Complex.I • signed i b)) := by
  apply Push.of_lift ((signed_ready i b).scale hs)
  intro r hr U V hu hv
  rw [smul_smul]
  exact h.increase hu hv i b (mul_nonneg hr hs)

theorem quarter_ev (ψ : Wave X) (i : X) : ev (quarter ψ) (pauliX i) = ev ψ (W i) := by
  simp only [pauliX,ev_add,quarter_ladder,ite_true,Bool.false_eq_true,ite_false,W,ev_smul,ev_sub]
  ring

structure Probe (A : Op X) (c : ℝ) : Prop where
  nn : 0 ≤ c
  herm : A.IsHermitian
  size : ∀ ψ, mass ψ = 1 → |(ev ψ A).re| ≤ c
  ready : ∀ {z : ℂ}, 0 ≤ z.re → Ready (z • A)
  push : ∀ {φ : Op X →L[ℂ] ℂ} {C s : ℝ}, Meter φ C → 0 ≤ s → Push φ (s • A)

theorem probe_W (i : X) : Probe (W i) 1 := by
  refine ⟨zero_le_one,W_h i,?_,?_,?_⟩
  · intro ψ hψ
    simpa only [quarter_ev,quarter_norm,hψ] using Profile.x_le (quarter ψ) i
  · intro z hz s hs
    rw [smul_smul]
    exact W_gen i (by simpa using mul_nonneg hs hz)
  intro φ C s h hs
  have he : W i = Complex.I • signed i false + Complex.I • signed i true := by
    simp [W,signed,sub_eq_add_neg]
  rw [he,smul_add]
  exact (h.push _ _ hs).add (h.push _ _ hs)

theorem Probe.add (ha : Probe A a) (hb : Probe B b) : Probe (A+B) (a+b) := by
  refine ⟨add_nonneg ha.nn hb.nn,ha.herm.add hb.herm,?_,?_,?_⟩
  · intro ψ hψ
    rw [ev_add,Complex.add_re]
    exact (abs_add_le ..).trans (add_le_add (ha.size _ hψ) (hb.size _ hψ))
  · intro z hz
    rw [smul_add]
    exact (ha.ready hz).add (hb.ready hz)
  intro φ C s h hs
  rw [smul_add]
  exact (ha.push h hs).add (hb.push h hs)

end XY.Square.Pin
