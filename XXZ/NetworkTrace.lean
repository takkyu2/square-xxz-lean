module

public import XXZ.NetworkPadding

/-!
# Trace inequalities under restrictions, with coincident marks allowed
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

theorem Bounded.pull (hv : Bounded d J V C) (h : Prepared d) (hm : 0 < magnetization p)
    (f : τ → κ) : Bounded d (fun i => J i ∘ f) (V ∘ f) C := by
  intro A hA B
  rw [← push_reward]
  have hh : Tendsto (fun t => reward (pad (push f A) t) (push f B) V)
      (𝓝[>] 0) (𝓝 (reward (push f A) (push f B) V)) := by
    have hh : ContinuousAt (fun t => reward (pad (push f A) t) (push f B) V) 0 := by
      unfold reward pad
      fun_prop
    simpa only [show pad (push f A) 0 = push f A by ext; simp [pad]] using hh.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hv (push_pad f hA ht) (push f B)).trans
    (add_le_add_left (pad_form h hm J f hA B ht) _)

theorem Bounded.congr {H : Marks d κ} (hv : Bounded d J V C)
    (hd : Prepared d) (hm : 0 < magnetization p)
    (hh : ∀ X Y, Sources.price d J X Y = Sources.price d H X Y) : Bounded d H V C := by
  intro X hX Y
  have he : form d J hX Y = form d H hX Y := by
    apply tendsto_nhds_unique _ (hd.quadratic H hm hX Y)
    simpa only [hh] using hd.quadratic J hm hX Y
  rw [← he]
  exact hv hX Y

omit [Fintype τ] in
theorem Bounded.average (h : Prepared d) (hm : 0 < magnetization p)
    (S : Finset τ) (hs : 0 < S.card) (F : τ → κ → ℝ)
    (hf : ∀ j ∈ S, Bounded d J (F j) C) :
    Bounded d J (fun i => (∑ j ∈ S, F j i) / S.card) C := by
  apply of_energy h hm
  intro t ht
  rw [graph h hm]
  let w := weight d J ht
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast hs
  have aux (i j : κ) :
      w i j * ((∑ k ∈ S, F k i) / S.card - (∑ k ∈ S, F k j) / S.card)^2 ≤
      ∑ k ∈ S, w i j * (F k i - F k j)^2 / S.card := by
    rw [← sum_div,← mul_sum,mul_div_assoc,← sub_div,← sum_sub_distrib,div_pow]
    apply mul_le_mul_of_nonneg_left _ (weight_pos h hm J ht i j)
    rw [div_le_iff₀ (by positivity),sq (S.card:ℝ),← mul_assoc,div_mul_cancel₀ _ hp.ne',
      mul_comm]
    exact sq_sum_le_card_mul_sum_sq ..
  apply le_trans (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => aux i j)
  simp_rw [show ∀ i, (∑ j, ∑ k ∈ S, w i j * (F k i - F k j)^2 / S.card) =
      ∑ k ∈ S, ∑ j, w i j * (F k i - F k j)^2 / S.card from fun i => sum_comm]
  rw [sum_comm]
  have he : (∑ _k ∈ S, C / (S.card:ℝ)) = C := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  apply le_trans _ he.le
  apply sum_le_sum
  intro k hk
  simp only [← sum_div]
  exact div_le_div_of_nonneg_right ((graph h hm J ht _).ge.trans
    ((hf k hk).energy_le ht)) hp.le

end XY.Square.Network
