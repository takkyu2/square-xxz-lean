module

public import XXZ.BeaconTransfer
public import XXZ.BeaconScalar

/-!
# Strong convergence of the phase directions followed by summation at fixed windows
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

theorem size_iter : Tendsto (fun j : ℕ × ℕ => (Azimuth.size j.1,j.2)) iter iter := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  exact iter_in.mpr (size_limit.eventually (iter_in.mp hS))

def defect (g : Box t K μ) (k : ℕ) := len ((direction g.L k-1) *ᵥ g.v)

theorem tends (σ : Series t K μ ω) (hw : Minimizes t K μ ω)
    (hm : transverse ω = M t K μ) (hp : 0 < M t K μ) :
    Tendsto (fun j => defect (σ.p j.2) j.1) iter (𝓝 0) := by
  let c := M t K μ/2
  have hc : 0 < c := half_pos hp
  have h₁ : condensate ω = c^2 := by rw [hw.condensate_eq hm]; unfold c; ring
  have h₂ : (amplitude ω).re = c := by rw [transverse_eq hw.1.1] at hm; unfold c; linarith
  have he (b) : Tendsto (fun j => len (shiftWide (σ.p j.2).L (Azimuth.size j.1) b c *ᵥ
      (σ.p j.2).v)) iter (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_apply,len] using ((σ.scalar b h₁ h₂).comp size_iter).sqrt
  have hd : Tendsto (fun j : ℕ × ℕ => √(down (j.1^6))) iter (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_apply,len] using (down_limit.comp
      ((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp iter_R)).sqrt
  have hs := ((((he false).add hd).const_mul (1+c)).add ((he true).const_mul c)).div_const (c^2)
  rw [add_zero,mul_zero,mul_zero,add_zero,zero_div] at hs
  apply squeeze_zero (fun _ => len_nn _) _ hs
  intro j
  apply (le_div_iff₀' (sq_pos_of_pos hc)).mpr
  have hh := scalar (wide_norm (σ.p j.2).L (Azimuth.size j.1) false) (σ.p j.2).unit hc.le (j.1^6)
  rw [Tower.wide_adj] at hh
  exact hh

theorem phase (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    (σ : Series t K μ ω) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, defect (σ.p i) k ≤ 7*tail k := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (fixed hp hw σ)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 2] with k h₀ hk
  obtain ⟨m,hk',h₁⟩ := ((eventually_ge_atTop k).and (iter_in.mp
    ((tends σ hw hm hp.2).eventually (ge_mem_nhds (show 0 < tail k from down_pos _))))).exists
  filter_upwards [h₁,(eventually_all_finset (Ico k m)).mpr
    (fun l hl => hn l (h₀.trans (mem_Ico.mp hl).1))] with i hi he
  have hx := telescope (ψ:=(σ.p i).v) hk hk' fun l hhl hhm => he l (mem_Ico.mpr ⟨hhl,hhm⟩)
  have hy := len_add ((direction (σ.p i).L k-direction (σ.p i).L m) *ᵥ (σ.p i).v)
    ((direction (σ.p i).L m-1) *ᵥ (σ.p i).v)
  rw [← add_mulVec,sub_add_sub_cancel] at hy
  change defect (σ.p i) m ≤ tail k at hi
  unfold defect at hi ⊢
  linarith only [hx,hy,hi,show 0 < tail m from down_pos _]

end XY.Square.Beacon
