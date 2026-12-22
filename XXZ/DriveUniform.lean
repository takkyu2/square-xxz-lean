module

public import XXZ.DriveSlow
public import XXZ.RadiusPower

/-!
# Resolving every fixed window at a polynomial energy scale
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
variable {s₁ : ι → ℝ}

theorem coherent_road (ht : 0 < p.1) (hp : Suitable p) (m : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ R : ℕ, s^(m+1)*(R+3:ℝ) < δ →
      ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → Zone q.1 q.2.1 →
      ∀ L ≥ N, coherent q L R s ε ∧ Pin.hit p q (s^14) (fun _ : Fin 1 => (0:Site L)) := by
  obtain ⟨δ,hδ,h⟩ := Radius.power p ht hp m ε he
  refine ⟨δ,hδ,?_⟩
  intro s hs R hR
  obtain ⟨r,N,hr,hh⟩ := h s hs (R+2) (by push_cast; linarith)
  have ha : Agree p.1 p.2.1 p.2.2 := by
    rcases hp with h|⟨h,hμ⟩
    · exact Selection.plane_agreement ht h _
    rw [h]
    exact field_agree ht hμ
  obtain ⟨r',N',hr',hh'⟩ := Pin.simultaneous ht ha 1 (pow_pos hs 14)
  refine ⟨min r r',max N N',lt_min hr hr',?_⟩
  intro q hq hz L hl
  refine ⟨?_,hh' q (lt_min_iff.mp hq).2 hz L (max_le_iff.mp hl).2 _⟩
  intro v hv hc
  apply mean_bound
  intro y
  have hd : max (liftSite R y).1.natAbs (liftSite R y).2.natAbs ≤ R+2 := by
    simp only [liftSite,Function.Embedding.coeFn_mk,Int.natAbs_natCast]
    have h₁ := ZMod.val_lt y.1
    have h₂ := ZMod.val_lt y.2
    omega
  rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add] at hc
  have he' := hh q (lt_min_iff.mp hq).1 hz.pos hz.bound L (max_le_iff.mp hl).1 v hv hc 0 _ hd
  rw [norm_sub_rev]
  simpa only [zero_add,windowMap,Function.comp_apply] using he'.le

theorem drivenAt (ht : 0 < p.1) (hp : Band.Suitable p)
    (hd : ∀ i, 0 < s₁ i) (hz : Tendsto s₁ 𝒰 (𝓝 0)) (hn : Scope l N)
    (he : 0 < ε) {e : ι → ℝ} (he' : ∀ i, 0 ≤ e i) (h₀ : Tendsto e 𝒰 (𝓝 0))
    (hm : ∀ i, coherent (l.z i) (l.L i) (N i) (s₁ i) (e i))
    {η : ι → ℝ} (hη : Tendsto η 𝒰 (𝓝 0))
    (hh : ∀ i, ∃ u : Wave (Site (l.L i)), mass u = 1 ∧ Faint.cost (l.z i) u ≤ s₁ i^14 ∧
      magnetization p - η i ≤ Pulse.val u (W 0))
    (hu : ∀ i, mass (α i) = 1) (hc : ∀ i, Faint.cost (l.z i) (α i) ≤ s₁ i^14) :
    ∀ᶠ i in (𝒰 : Filter ι),
      |window (inBox (l.L i) (α i)) (square (N i)) - magnetization p^2/4| < ε := by
  let d : Clock l := ⟨fun i => s₁ i^2,fun i => sq_pos_of_pos (hd i),by simpa using hz.pow 2⟩
  have hv : View d N := view hn d hd he' (hz.congr fun i => by
    dsimp only [d]; rw [sq,mul_div_cancel_right₀ _ (hd i).ne']) h₀ (Eventually.of_forall hm)
  have hx (i) : d.s i ^ 7 = s₁ i ^ 14 := (pow_mul (s₁ i) 2 7).symm
  have ht' := trial_of_cost d (Eventually.of_forall hu)
    (Eventually.of_forall fun i => (hc i).trans_eq (hx i).symm)
  choose β hb hb' hw using hh
  have hβ := trial_of_cost d (Eventually.of_forall hb)
    (Eventually.of_forall fun i => (hb' i).trans_eq (hx i).symm)
  apply view_window ht hp hv ht' (as_peak hβ _) he
  exact peak_lower ht ⟨trial_soft hβ,hβ.unit⟩ hη
    (Eventually.of_forall hw)

theorem driven (ht : 0 < p.1) (hp : Band.Suitable p)
    (hd : ∀ i, 0 < s₁ i) (hz : Tendsto s₁ 𝒰 (𝓝 0)) (hn : Scope l N)
    (he : 0 < ε) {e : ι → ℝ} (he' : ∀ i, 0 ≤ e i) (h₀ : Tendsto e 𝒰 (𝓝 0))
    (hm : ∀ i, coherent (l.z i) (l.L i) (N i) (s₁ i) (e i))
    (hh : ∀ i, Pin.hit p (l.z i) ((s₁ i)^14) (fun _ : Fin 1 => (0:Site (l.L i))))
    (hu : ∀ i, mass (α i) = 1) (hc : ∀ i, Faint.cost (l.z i) (α i) ≤ s₁ i^14) :
    ∀ᶠ i in (𝒰 : Filter ι),
      |window (inBox (l.L i) (α i)) (square (N i)) - magnetization p^2/4| < ε := by
  apply drivenAt ht hp hd hz hn he he' h₀ hm
    (η:=fun i => s₁ i^14) (by simpa using hz.pow 14) _ hu hc
  intro i
  obtain ⟨u,hv,hc',hw⟩ := of_hit (hh i)
  exact ⟨u,hv,hc'.le,hw.le⟩

end XY.Square.Drive
