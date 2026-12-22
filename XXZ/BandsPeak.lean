module

public import XXZ.BandsCeil
public import XXZ.TorWeight
public import XXZ.AxisIntensity

/-!
# A zero momentum lower bound survives in every finite observation window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open EasyAxis

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b : ℝ} {ω η : State} {F : Finset Cell}

def mainAxis (q : Bool) (t K : ℝ) := if q then 2*t ≤ K else K ≤ 2*t

theorem central (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (q : Bool) :
    spectrum hg q 0 1 = ∑ i : Site L, modeCost hg q (liftSite L i) 0 := by
  have he : (1 : ℝ → ℝ) = fun y => y^0 := by ext; simp
  rw [he,fourier hl ht hg (power 0)]
  simp only [zero_tone,Complex.one_re,one_mul,modeCost,coeff,CellOrder.lifted]

theorem peak_axis (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hq : mainAxis q t K) :
    blended hg a 0 1 ≤ spectrum hg q 0 1 := by
  rw [blended,mix_apply,central hl ht hg,central hl ht hg,central hl ht hg,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases q
  · have hh := (le_abs_self _).trans (order_plane hl ht hk hq hg (liftSite L i))
    linarith only [mul_le_mul_of_nonneg_left hh ha.1]
  have hh := order_axis hl ht hq hg (liftSite L i)
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ha.2)]

theorem test_at_origin (L : ℕ) (hF : F.Nonempty) : test F (0 : Site L) = 1 := by
  have hn : (F.card:ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  simp [Momentum.test,Gram.square,Gram.cross,sq,hn]

theorem window_bound (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hq : mainAxis q t K)
    (hF : F.Nonempty) :
    blended hg a 0 1 ≤ volume L * Gram.square (kernel q (inBox L ψ)) F := by
  obtain ⟨m,hm⟩ := has_count hl ht hk hg
  have hi := Momentum.result hl ht hk.le hg hm q
    (by cases q <;> simp [Instrument.weight] <;> positivity)
  refine (peak_axis hl ht hk hg ha hq).trans ?_
  rw [zero_moment,← hi.window,← one_mul (structureFactor q ψ 0),← test_at_origin L hF]
  exact single_le_sum (f:=fun p => test F p * structureFactor q ψ p)
    (fun i _ => mul_nonneg (test_nonneg _ _) (hi.pos _)) (mem_univ _)

structure Detected (t K a b : ℝ) : Prop where
  along : ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧ (∀ i, Even (l i+3)) ∧
    ∀ c < b, ∀ᶠ i in atTop, ∀ {ψ : Wave (Site (l i))} (hg : Ground t K (2*K) (l i) ψ),
      c * volume (l i) ≤ blended hg a 0 1

def Witness (t K b : ℝ) (ω : State) := Selected t K ω ∧
  ∀ q, mainAxis q t K → b ≤ Gram.weight (kernel q ω)

theorem Detected.witness (h : Detected t K a b) (ht : 0 < t) (hk : 0 < K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : ∃ ω, Witness t K b ω := by
  obtain ⟨l,hl,he,hb⟩ := h.along
  choose φ hg using fun i => exists_ground t K (2*K) (l i)
  obtain ⟨ω,_,u,hu,hw⟩ := bulk_subseq l φ hl hg
  refine ⟨ω,⟨⟨l ∘ u,fun i => φ (u i),hl.comp hu.tendsto_atTop,hw,fun i =>
    ⟨he _,hg _,has_count (he _) ht hk (hg _)⟩⟩⟩,fun q hq => ?_⟩
  apply Gram.weight_bound
  intro F hF
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hs : Continuous (fun f : Cell → ℝ => Gram.square f F) := by
    unfold Gram.square Gram.cross
    fun_prop
  apply ge_of_tendsto ((hs.comp (kernel_cont q)).continuousAt.tendsto.comp hw)
  filter_upwards [hu.tendsto_atTop.eventually (hb c hc)] with i hi
  have hv := hg (u i)
  exact le_of_mul_le_mul_right (((hi hv).trans (window_bound (he _) ht hk hv ha hq hF)).trans_eq
    (mul_comm ..)) (volume_pos _)

end XY.Square.Bands
