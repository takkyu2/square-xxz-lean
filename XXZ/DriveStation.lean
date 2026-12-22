module

public import XXZ.DriveFace

/-!
# Stationarity on a supporting face without a gap hypothesis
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
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem variation (ha : A.IsHermitian) (u v : Wave X) (t : ℝ) :
    Pulse.val (u+(t:ℂ) • v) A = Pulse.val u A + 2*t*(br v (A *ᵥ u)).re + t^2*Pulse.val v A := by
  have he := Band.real_polar ha u ((t:ℂ) • v)
  rw [smul_br,Complex.conj_ofReal,Complex.re_ofReal_mul] at he
  have hv : Pulse.val ((t:ℂ) • v) A = t^2*Pulse.val v A := by
    rw [Pulse.val,ev_scale,Complex.smul_re,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  rw [hv] at he
  linarith only [he]

theorem at_top_line (hb : b ≤ 0) (h : ∀ t : ℝ, 2*t*r+t^2*b ≤ 0) : r = 0 := by
  by_contra hr
  let t := r/(1-b)
  have he : t*(1-b) = r := div_mul_cancel₀ _ (by linarith)
  have hh : t ≠ 0 := div_ne_zero hr (by linarith)
  nlinarith only [congrArg (fun u => t*u) he,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hb,
    h t,sq_pos_of_ne_zero hh]

theorem Face.orth (h : Face l P) (hu : Mild l α) (hz : value l P α = 0) (hv : Mild l β) :
    Tendsto (fun i => (br (β i) (P i *ᵥ α i)).re) 𝒰 (𝓝 0) := by
  have ha := value_limit h.bound hu.small
  rw [hz] at ha
  have hb := value_limit h.bound hv.small
  have hc := value_limit h.bound (hu.add hv).small
  let r := (value l P (fun i => α i + β i) - 0 - value l P β)/2
  have hr : Tendsto (fun i => (br (β i) (P i *ᵥ α i)).re) 𝒰 (𝓝 r) := by
    refine (((hc.sub ha).sub hb).div_const 2).congr fun i => ?_
    rw [Band.real_polar (h.herm i),mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))]
  suffices r = 0 by rwa [this] at hr
  apply at_top_line (h.upper _ hv)
  intro t
  have ht := hu.add (hv.smul (t:ℂ))
  have hx := (ha.add (hr.const_mul (2*t))).add (hb.const_mul (t^2))
  rw [zero_add] at hx
  rw [← tendsto_nhds_unique_of_eventuallyEq (value_limit h.bound ht.small) hx
    (Eventually.of_forall fun i => variation (h.herm i) _ _ _)]
  exact h.upper _ ht

theorem Face.add (h : Face l P) (hu : Mild l α) (hz : value l P α = 0) (hv : Mild l β)
    (he : value l P β = 0) : value l P (fun i => α i + β i) = 0 := by
  have ht := (((h.orth hu hz hv).const_mul 2).add (value_limit h.bound hv.small)).add
    (value_limit h.bound hu.small)
  rw [mul_zero,hz,he,add_zero,add_zero] at ht
  apply Tendsto.limUnder_eq
  refine ht.congr fun i => ?_
  rw [← Band.real_polar (h.herm i)]
  ring

end XY.Square.Drive
