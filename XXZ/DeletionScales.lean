module

public import XXZ.DeletionSize

/-!
# Finitary estimates uniform over all tests in a growing polynomial window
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

def test (p q : Parameters) (n j : ℕ) (r : ℝ) (L : ℕ) (h : ℝ) :=
  ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 h E L ψ →
    ∀ k : ℕ, 0 < k → ∀ S T : Finset (Site L), Disjoint S T →
    n*(k+4:ℝ)^2 ≤ S.card → n*(k+4:ℝ)^2 ≤ T.card →
    ∀ o, (∀ x ∈ S ∪ T, Cloud.Inside (n^(j+1)) (o+x)) →
    Sure ψ (4*((2*r/Cloud.level p)^k)^2)
      (survives ψ S T (rate S T) (Cloud.level p) r k)

theorem late (hs : 0 < s) (L : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ |h| ≤ 1 ∧ 4*|h| * ‖XY.transverse (Site L)‖ ≤ s^16 := by
  have h : Tendsto (fun h : ℝ => 4*|h| * ‖XY.transverse (Site L)‖) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).abs.const_mul 4).mul_const ‖XY.transverse (Site L)‖
  filter_upwards [self_mem_nhdsWithin,
    (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (pow_pos hs _)),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hh hx'
  exact ⟨hx,by rwa [abs_of_pos (show 0 < x from hx)],hh⟩

theorem scales (ht : 0 < p.1) (hk : Band.Suitable p) (hp : 0 < Cloud.level p)
    (hr : 0 < r) (hu : r ≤ 1) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ q in 𝓝 p, Zone q.1 q.2.1 →
      ∀ᶠ L in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), test p q n j r L h := by
  let e := r^2/2400
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := by unfold e; nlinarith only [pow_le_one₀ hr.le hu (n:=2)]
  obtain ⟨δ,R₀,hδ,H⟩ := Cloud.ready ht hk (17*(j+1)) he he'
  let C := 4096*(Cloud.fee p+1)/r^4
  let t (n : ℕ) := (n:ℝ)^((↑(17:ℕ) : ℝ)⁻¹)
  have h₀ (n : ℕ) : t n ^ 17 = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)
  have hbig : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ((↑(17:ℕ) : ℝ)⁻¹))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop R₀,eventually_ge_atTop 1,hbig.eventually (eventually_ge_atTop 1),
    hbig.eventually (eventually_ge_atTop (Cloud.fee p+1)),hbig.eventually (eventually_ge_atTop C),
    ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop hbig).eventually (gt_mem_nhds hδ),
    hbig.inv_tendsto_atTop.eventually (ge_mem_nhds (show 0 < e^2/100 by positivity))]
    with n hn hn' h₁ h₂ h₃ h₄ h₅
  have h₆ : 0 < (t n)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le h₁)
  have hh : R₀ ≤ n^(j+1) := hn.trans (le_self_pow₀ hn' (by omega))
  obtain ⟨b,N,hb,ht'⟩ := H _ h₆ h₅ _ hh (within h₁ h₄ (h₀ n) j) (room h₁ h₂ (h₀ n) j)
  filter_upwards [Metric.ball_mem_nhds p hb] with q hq hq'
  filter_upwards [eventually_ge_atTop N] with L hl
  obtain ⟨hw,hf⟩ := ht' q hq hq' L hl
  filter_upwards [late h₆ L] with h hh
  intro E ψ hg k hx S T hd hs ht o hi
  have h₇ : 4096*Cloud.fee q ≤ t n*r^4 := by
    apply le_trans (b:=4096*(Cloud.fee p+1)) (by gcongr)
    exact (div_le_iff₀ (pow_pos hr _)).mp h₃
  rw [← h₀ n] at hs ht
  exact robust hw hp hq' (sized h₁ hr (hf.trans h₂) h₇ hs) (sized h₁ hr (hf.trans h₂) h₇ ht)
    hd hi hg hh.1 (by unfold e; linarith) hh.2.2 hh.2.1 hr hu hx

end XY.Square.Deletion
