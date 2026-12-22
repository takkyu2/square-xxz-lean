module

public import XXZ.SwapForm

/-!
# Averaging a skew hopping difference with one exception budget per endpoint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}

variable {X : Type} [Fintype X] {u v : Wave X} {S T : Finset (Config X)}
  {U : Perm X} {P : Config X → Prop}

def flux (u : Wave X) (f : Test X) (U : Perm X) (σ : Config X) :=
  ‖u σ‖ * ‖u (U σ)‖ * (f σ - f (U σ))

omit [Fintype X] in
theorem wt_perm (u : Wave X) (U : Perm X) (S : Finset (Config X)) :
    wt u (S.map U.toEmbedding) = ∑ i ∈ S, ‖u (U i)‖^2 := by rw [wt,sum_map]; rfl

theorem flux_estimate (h : mass u = 1) {f : Test X}
    (he : ∑ σ ∈ S, jump u f U σ ≤ r) : ∑ σ ∈ S, |flux u f U σ| ≤ √r := by
  have hs : ∑ σ ∈ S, ‖u (U σ)‖^2 ≤ 1 := by
    rw [← wt_perm,← h]
    exact wt_mono u (subset_univ _)
  have hl := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun σ => ‖u (U σ)‖) (fun σ => ‖u σ‖ * |f σ - f (U σ)|)
  simp only [mul_pow,sq_abs] at hl
  simp only [flux,abs_mul,abs_norm,mul_comm ‖u _‖ ‖u (U _)‖,mul_assoc]
  apply hl.trans
  simpa only [jump,Real.sqrt_one,one_mul] using mul_le_mul (Real.sqrt_le_sqrt hs)
    (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem poor_estimate (hp : ∀ σ, u σ ≠ 0) (hm : mass v ≤ 1)
    (hs : wt u S ≤ p) (ht : wt u (S.map U.toEmbedding) ≤ p) :
    ∑ σ ∈ S, |flux u (scale u v) U σ| ≤ 2*√p := by
  have h1 (T : Finset (Config X)) : ∑ i ∈ T, |(v i).re|^2 ≤ 1 := by
    apply le_trans _ hm
    apply le_trans _ (wt_mono v (subset_univ T))
    exact sum_le_sum fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  rw [wt_perm] at ht
  have h2 := h1 (S.map U.toEmbedding)
  rw [sum_map] at h2
  have h3 := (Real.sum_mul_le_sqrt_mul_sqrt S (fun i => |(v i).re|) (fun i => ‖u (U i)‖)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (h1 S)) (Real.sqrt_le_sqrt ht)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h4 := (Real.sum_mul_le_sqrt_mul_sqrt S (fun i => |(v (U i)).re|) (fun i => ‖u i‖)).trans
    (mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt hs)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [two_mul,← one_mul (√p),← Real.sqrt_one]
  apply le_trans _ (add_le_add h3 h4)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [flux,show ‖u i‖ * ‖u (U i)‖ * (scale u v i - scale u v (U i)) =
      (v i).re * ‖u (U i)‖ - (v (U i)).re * ‖u i‖ by
    rw [scale_eq hp v i,scale_eq hp v (U i)]; ring]
  simpa only [abs_mul,abs_norm] using abs_sub ((v i).re * ‖u (U i)‖) ((v (U i)).re * ‖u i‖)

theorem sum_flux (hp : ∀ σ, u σ ≠ 0) (h : mass u = 1) (hm : mass v ≤ 1)
    (hin : Function.Involutive U) (hP : Sure u p P)
    (hF : ∀ T : Finset (Config X), T ⊆ S → (∀ i ∈ T, P i) →
      ∑ i ∈ T, jump u (scale u v) U i ≤ r)
    (hG : ∀ T : Finset (Config X), T ⊆ S.map U.toEmbedding → (∀ i ∈ T, P i) →
      ∑ i ∈ T, jump u (scale u v) U i ≤ r) :
    |∑ i ∈ S, flux u (scale u v) U i| ≤ 2*√r + 2*√p := by
  let V := S.filter fun i => ¬ P i
  let W := V.filter fun i => ¬P (U i)
  have hv : V ⊆ S := filter_subset ..
  have hv' (i) (hi : i ∈ V) : ¬P i := (mem_filter.mp hi).2
  have hw : wt u W ≤ p := hP W fun i hi => hv' i (mem_filter.mp hi).1
  have hw' : wt u (W.map U.toEmbedding) ≤ p := by
    apply hP
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  have hn := poor_estimate hp hm hw hw'
  let R := V.filter fun i => P (U i)
  have hr : R ⊆ S := (filter_subset ..).trans hv
  have he := hG (R.map U.toEmbedding) (map_subset_map.mpr hr) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2)
  have hd := flux_estimate h he
  rw [sum_map] at hd
  have hu (i) : |flux u (scale u v) U (U.toEmbedding i)| =
      |flux u (scale u v) U i| := by
    change |flux u (scale u v) U (U i)| = _
    rw [flux,flux,hin i,mul_comm ‖u (U i)‖]
    simp only [abs_mul,abs_sub_comm]
  simp only [hu] at hd
  have hx := flux_estimate h (hF (S.filter P) (filter_subset ..) (fun i hi => (mem_filter.mp hi).2))
  apply (abs_sum_le_sum_abs ..).trans
  rw [← sum_filter_add_sum_filter_not S P,← sum_filter_add_sum_filter_not V (fun i => P (U i)),
    two_mul,add_assoc]
  exact add_le_add hx (add_le_add hd hn)

def current (x y : Site L) := hop x y - hop y x

def fromTo (x y : Site L) := univ.filter fun σ : Config (Site L) => σ x = true ∧ σ y = false

theorem inverse (x y : Site L) : Function.Involutive (turn x y) := by
  intro σ
  ext i
  simp [turn_apply]

theorem bracket (hp : ∀ σ, ψ σ ≠ 0) (v : Wave (Site L)) (hne : x ≠ y) :
    (br v (current x y *ᵥ modulus ψ)).re =
      ∑ σ ∈ fromTo x y, flux ψ (scale ψ v) (turn x y) σ := by
  rw [current,sub_mulVec,br_sub,Complex.sub_re,br,br,Complex.re_sum,Complex.re_sum]
  conv_lhs => rhs; rw [← Equiv.sum_comp (turn x y)]
  rw [← sum_sub_distrib,fromTo,sum_filter]
  apply sum_congr rfl
  intro σ _
  rw [hop_action hne,hop_action (Ne.symm hne)]
  have ht : (turn x y σ) ∘ Equiv.swap y x = σ := by
    rw [Equiv.swap_comm]
    exact inverse x y σ
  rw [ht]
  have h1 : turn x y σ x = σ y := by simp [turn_apply]
  have h2 : turn x y σ y = σ x := by simp [turn_apply]
  rw [h1,h2]
  split
  · simp only [modulus,Complex.mul_re,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,flux]
    rw [scale_eq hp v σ,scale_eq hp v (turn x y σ)]
    rw [turn_apply]
    ring
  simp

theorem matrix_element {v : Wave (Site L)} (hp : ∀ σ, ψ σ ≠ 0) (hu : mass ψ = 1) (hm : mass v ≤ 1)
    {w : Test (Site L) → ℝ} (he : Safe ψ a p w (turn x y)) :
    |(br v (current x y *ᵥ modulus ψ)).re| ≤ 2*√(w (scale ψ v)) + 2*√p := by
  by_cases hn : x = y
  · subst y
    simp [current,br_zero]
    positivity
  rw [bracket hp v hn]
  obtain ⟨P,hP,_,hF⟩ := he.exists_set
  exact sum_flux hp hu hm (inverse x y) hP (fun _ _ => hF _ _) (fun _ _ => hF _ _)

end XY.Square.SwapTail
