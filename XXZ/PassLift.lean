module

public import XXZ.PassBands

/-!
# Summing truncation bands to pay the full first absolute moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}

def variation (u : Wave X) (f : SwapTail.Test X) (e : Perm X) (σ : Config X) :=
  ‖u σ‖^2 * |f σ-f (e σ)|

omit [Fintype X] in
theorem jump_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : wt u S ≤ a^2) (hh : ∑ σ ∈ S, SwapTail.jump u f e σ ≤ b^2) :
    ∑ σ ∈ S, variation u f e σ ≤ a*b := by
  have he := sum_mul_sq_le_sq_mul_sq S (fun σ => ‖u σ‖)
    (fun σ => ‖u σ‖*|f σ-f (e σ)|)
  simp only [← mul_assoc,← sq,mul_pow,sq_abs] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact he.trans (mul_le_mul hS hh (by positivity) (sq_nonneg _))

theorem rare_zero : Tendsto rare atTop (𝓝 0) := by
  unfold rare
  simpa only [Pi.inv_apply,zero_pow (by decide : (4:ℕ) ≠ 0)] using
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop.pow 4)

theorem Bands.small (h : Bands u e f D m) (hp : ∀ σ, u σ ≠ 0) (hd : 0 ≤ D) :
    ∀ S, wt u S ≤ rare m → ∑ σ ∈ S, variation u f e σ ≤ 4*D/(2:ℝ)^m := by
  have he : ∀ᶠ n in atTop, ∀ σ, rare n < ‖u σ‖^2 :=
    eventually_all.mpr fun σ => rare_zero.eventually (gt_mem_nhds
      (sq_pos_of_pos (norm_pos_iff.mpr (hp σ))))
  obtain ⟨n,hn,hf⟩ := ((eventually_ge_atTop m).and he).exists
  suffices ∀ i, m ≤ i → i ≤ n → ∀ S, wt u S ≤ rare i →
      ∑ σ ∈ S, variation u f e σ ≤ 4*D/(2:ℝ)^i from this m le_rfl hn
  intro i hi hi'
  induction hi' using Nat.decreasingInduction with
  | self =>
    intro S hS
    have hv : S = ∅ := eq_empty_of_forall_notMem fun σ hσ => (hf σ).not_ge
      ((single_le_sum (f:=fun x => ‖u x‖^2) (fun _ _ => sq_nonneg _) hσ).trans hS)
    rw [hv,sum_empty]
    positivity
  | of_succ i hi' ih =>
    intro S hS
    obtain ⟨P,hP,hF⟩ := h (i+1) (by omega)
    let T := S.filter P
    let U := S.filter fun σ => ¬P σ
    have ha : wt u T ≤ (((2:ℝ)^i)⁻¹^2)^2 := by
      rw [← pow_mul]
      exact (wt_mono u (filter_subset _ _)).trans hS
    have hb := jump_le (by positivity) (by positivity) ha
      (hF T (fun _ h => (mem_filter.mp h).2))
    have hu := ih (by omega) U (hP U (fun _ h => (mem_filter.mp h).2))
    rw [← sum_filter_add_sum_filter_not S P]
    apply (add_le_add hb hu).trans_eq
    rw [pow_succ]
    field_simp
    ring

theorem Bands.lift (h : Bands u e f D m) (hp : ∀ σ, u σ ≠ 0) (hd : 0 ≤ D)
    (hu : mass u = 1) :
    ∑ σ, variation u f e σ ≤ (2^m+4:ℝ)*D := by
  obtain ⟨P,hP,hF⟩ := h m le_rfl
  let T := univ.filter P
  let U := univ.filter fun σ => ¬P σ
  have ha : wt u T ≤ (1:ℝ)^2 :=
    (wt_mono u (subset_univ T)).trans_eq (by rw [one_pow]; exact hu)
  have hb := jump_le zero_le_one (by positivity) ha (hF T (fun _ h => (mem_filter.mp h).2))
  have hh := h.small hp hd U (hP U (fun _ h => (mem_filter.mp h).2))
  rw [← sum_filter_add_sum_filter_not univ P]
  apply (add_le_add hb hh).trans
  linarith only [div_le_self (by positivity : 0 ≤ 4*D)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m))]

end XY.Square.Pass
