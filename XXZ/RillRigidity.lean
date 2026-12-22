module

public import XXZ.RillPlan

/-!
# A positive shear stiffness independent of the auxiliary field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def Profile (A : Site L → ℝ) (B k : ℕ) :=
  mild A (↑(heightN B k):ℝ)⁻¹ ∧
  ∀ x : Site L, ∀ j < Whirl.rim k, x.2 = ↑(B*j:ℕ) → A x = Whirl.shape k 1 j

theorem Profile.fits (hf : Profile A (d₀*n) k) : Fits A d₀ n (Whirl.rim k) k := by
  intro i hi j _
  exact hf.2 _ _ hi.2 (by simp [Pass.site,atSite,tap,project,cell])

theorem rigidity (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∃ B : ℕ, 0 < B ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop,
      ∀ {L h E} {ψ : Wave (Site L)} {A : Site L → ℝ} {g : SwapTail.Test (Site L)} {a : ℝ},
      0 < h → h ≤ 1 → FieldGround t K μ h E L ψ →
      8*B ≤ L → B*Cut.len (k+1) ≤ L → Quiet ψ δ C (B*Cut.len (k+1)) →
      Profile A B k → 0 ≤ a → (∀ i, cost ψ g (A i.1) i ≤ a^2) → b ≤ a := by
  obtain ⟨l,hr,hl⟩ := ((ready_at hd C 1).and (eventually_ge_atTop 32)).exists
  have hl' : 0 < l := by omega
  let n := l^2
  let d₀ := 2^l
  have hn : 0 < n := by unfold n; positivity
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  have hcnt : 10001 ≤ (8*δ)^2/24*↑(n:ℕ) := by
    apply le_trans _ hr.count
    have h : (32:ℝ) ≤ l := by exact_mod_cast hl
    push_cast; linarith
  let B := d₀*n
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨D,hD,hc'⟩ := transport ht K μ hd (4*B)
  have hp := floor_pos hD hn
  refine ⟨B,hB,floor D n/2,by positivity,?_⟩
  have hv : Tendsto (fun k => loss (4*B) (↑(heightN B k):ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [loss,Pi.inv_apply,Function.comp_apply,mul_zero] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
      (height_limit hB)).inv_tendsto_atTop.const_mul (2*(↑(4*B:ℕ):ℝ)+1)
  filter_upwards [hv.eventually (ge_mem_nhds (show 0 < floor D n/2 by positivity))] with k hlk
  intro L h E ψ A g a hh hh' hg hL hl'₀ hq hf ha hs
  have h₁ := hq.plan hl' hl'₀ hc hr.rows hn
  have h₂ := hc' (by omega : 2*(4*B) ≤ L) hh hh' hg ha (by positivity) hf.1 hs
  have h₃ := pay ht hk hh hg hd hcnt hn hd₀ h₁ hf.fits hD
    (by unfold loss; positivity) h₂
  linarith only [hlk,h₃]

end XY.Square.Rill
