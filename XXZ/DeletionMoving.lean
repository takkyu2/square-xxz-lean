module

public import XXZ.DeletionScales
public import XXZ.CloudMoving

/-!
# Power tests for moving parameters from a single low-cost trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Deletion

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Strand Crossing SwapTail
open Pulse.Iso

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}
  {R : Config Y → Finset (Y × Y)} {e f : Y × Y} {h : ℝ}
variable {L N b₀ : ℕ} {p q : Parameters} {S T : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j₀ M₀ : ℕ} {δ γ : ℝ}

def probe (n : ℕ) := ((n:ℝ)^((↑(17:ℕ) : ℝ)⁻¹))⁻¹

theorem moving (ho : p ∈ Drive.regular) (hr : 0 < r) (hu : r ≤ 1) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ q L, n^(j+1) ≤ L →
      Radius.Frame p q (probe n) δ L →
      ∀ᶠ h in 𝓝[>] (0:ℝ), test p q n j r L h := by
  have hp : 0 < Cloud.level p := by have := ho.2; unfold Cloud.level; positivity
  let e := r^2/2400
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := by unfold e; nlinarith only [pow_le_one₀ hr.le hu (n:=2)]
  obtain ⟨δ,R₀,hδ,H⟩ := Cloud.moving ho (17*(j+1)) he he'
  let C := 4096*(Cloud.fee p+1)/r^4
  let t (n : ℕ) := (n:ℝ)^((↑(17:ℕ) : ℝ)⁻¹)
  have h₀ (n : ℕ) : t n ^ 17 = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)
  have hbig : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ((↑(17:ℕ) : ℝ)⁻¹))).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop R₀,eventually_ge_atTop 1,hbig.eventually (eventually_ge_atTop 1),
    hbig.eventually (eventually_ge_atTop (Cloud.fee p+1)),hbig.eventually (eventually_ge_atTop C),
    ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop hbig).eventually (gt_mem_nhds hδ),
    hbig.inv_tendsto_atTop.eventually (ge_mem_nhds (show 0 < e^2/100 by positivity))]
    with n hn hn' h₁ h₂ h₃ h₄ h₅
  have h₆ : 0 < (t n)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le h₁)
  have hh : R₀ ≤ n^(j+1) := hn.trans (le_self_pow₀ hn' (by omega))
  intro q L hl hF
  have hq' := hF.zone
  obtain ⟨hw,hf⟩ := H _ h₆ h₅ _ hh (within h₁ h₄ (h₀ n) j) (room h₁ h₂ (h₀ n) j) q L hl hF
  filter_upwards [late h₆ L] with h hh
  intro E ψ hg k hx S T hd hs ht o hi
  have h₇ : 4096*Cloud.fee q ≤ t n*r^4 := by
    apply le_trans (b:=4096*(Cloud.fee p+1)) (by gcongr)
    exact (div_le_iff₀ (pow_pos hr _)).mp h₃
  rw [← h₀ n] at hs ht
  exact robust hw hp hq' (sized h₁ hr (hf.trans h₂) h₇ hs) (sized h₁ hr (hf.trans h₂) h₇ ht)
    hd hi hg hh.1 (by unfold e; linarith) hh.2.2 hh.2.1 hr hu hx

end XY.Square.Deletion
