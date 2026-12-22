module

public import XXZ.FaultLift

/-!
# All moves failing local agreement have at least one end near a correction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {u w : Height (Edge L)} {p B m : ℝ}

def toll (w : Height (Edge L)) := cash w (base boundary)

def depart (w : Height (Edge L)) : Entries (Edge L) :=
  fun e F G => if Agrees e F then 0 else toll w e F G

def arrive (w : Height (Edge L)) : Entries (Edge L) :=
  fun e F G => if Agrees e G then 0 else toll w e F G

theorem legal_nn (e : Edge L) (F G : Index (Edge L)) : 0 ≤ legal L e F G := by
  unfold legal
  split_ifs <;> norm_num

namespace Gauge

theorem cover (g : Gauge boundary w p B) (e : Edge L) (F G : Index (Edge L)) :
    toll w e F G ≤ p * legal L e F G + depart w e F G + arrive w e F G := by
  have hn : 0 ≤ toll w e F G := g.nn _ _ _
  have hp := mul_nonneg (zero_le_one.trans g.half) (legal_nn e F G)
  unfold depart arrive
  split_ifs with hf hg hg
  · by_cases hh : base boundary e F G = 0
    · simpa [toll,cash,fee,hh] using hp
    obtain ⟨he,hG,hh'⟩ := hf.hop hh
    obtain ⟨hl,hb⟩ := transport hf hg hG he
    have hr : walls (switch e (best F)) ∆ loss F = G := by rw [← hl,← hb,restore]
    have hh0 : e ∉ walls (best F) := mt hf.center.mpr he
    simp only [legal,hh0,ite_false,hr,hb,ite_true,add_zero,mul_one,toll,cash,fee,hh',norm_one,one_mul]
    apply (div_le_iff₀ (g.pos _)).mpr
    have hs : G ⊆ F ∪ reach boundary e := by
      rw [← hG]
      intro f ht
      rcases mem_symmDiff.mp ht with h|h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ (mem_insert_of_mem h.1)
    exact (g.mono hs).trans (g.join (by_contra fun h => hh (base_far h G)))
  · linarith
  · linarith
  · linarith

theorem single_toll (g : Gauge boundary w p B) (e : Edge L) (F G : Index (Edge L)) :
    toll w e F G ≤ 2*‖adjusted g e (base boundary e) F G‖ := by
  have ht : w G / anchor w boundary e G ≤ 1 := (div_le_one (g.anchor_pos ..)).mpr
    (g.mono subset_union_left)
  exact (g.fee_le (.base boundary) e F G).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) ht) (norm_nonneg _))

theorem around (L : ℕ) (F : Index (Edge L)) (c : Edge L → ℝ)
    (hc : ∀ e, c e ≤ if Agrees e F then 0 else 6) :
    ∑ e, c e ≤ (48:ℝ)*(loss F).card := by
  refine (sum_le_sum fun e _ => hc e).trans ?_
  have hi (e : Edge L) : (if Agrees e F then (0:ℝ) else 6) =
      if ¬Disjoint (loss F) (reach boundary e) then 6 else 0 := by
    by_cases h : Disjoint (loss F) (reach boundary e) <;> simp [Agrees,h]
  simp_rw [hi]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : ((hits boundary (loss F)).card:ℝ) ≤ 8 * (loss F).card := by
    exact_mod_cast degree (regular L).degree (loss F)
  change ((hits boundary (loss F)).card:ℝ)*6 ≤ _
  linarith

theorem out_small (g : Gauge boundary w p B) (F : Index (Edge L)) :
    ∑ e, ∑ G, depart w e F G ≤ 48*(loss F).card := by
  apply around
  intro e
  by_cases h : Agrees e F
  · simp [depart,h]
  simp only [depart,h,ite_false]
  refine (sum_le_sum fun G _ => g.single_toll e F G).trans ?_
  rw [← Finset.mul_sum]
  linarith only [(g.base_cost e).entry F]

theorem in_small (g : Gauge boundary w p B) (G : Index (Edge L)) :
    ∑ e, ∑ F, arrive w e F G ≤ 48*(loss G).card := by
  apply around
  intro e
  by_cases h : Agrees e G
  · simp [arrive,h]
  simp only [arrive,h,ite_false]
  refine (sum_le_sum fun F _ => g.single_toll e F G).trans ?_
  rw [← Finset.mul_sum]
  linarith only [(g.base_cost e).back G]

end Gauge

end XY.Square.Walls
