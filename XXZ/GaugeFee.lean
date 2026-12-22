module

public import XXZ.GaugeTerms

/-!
# Global row and column bounds proportional to wall number
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

def fee (w : Index ι → ℝ) (M : Mat ι) (F G : Index ι) := ‖M F G‖ * (w G / w F)

def Localized (D : ι → Index ι) (M : ι → Mat ι) : Prop :=
  ∀ e F, F ∉ near D e → ∀ G, M e F G = 0

variable {M : ι → Mat ι} {c : ℝ}

theorem Gauge.nn (g : Gauge D w p B) (A : Mat ι) (F G) : 0 ≤ fee w A F G :=
  mul_nonneg (norm_nonneg _) (div_pos (g.pos _) (g.pos _)).le

theorem Gauge.fee_le (g : Gauge D w p B) (hm : Localized D M) (e : ι) (F G) :
    fee w (M e) F G ≤ 2 * (w G / anchor w D e G) * ‖adjusted g e (M e) F G‖ := by
  by_cases hh : F ∈ near D e
  · have he : anchor w D e F ≤ 2*w F :=
      (g.join hh).trans (mul_le_mul_of_nonneg_right g.two (g.pos _).le)
    rw [fee,adjusted,scaled]
    have hf := g.pos F
    have hg := g.pos G
    have hi := g.anchor_pos e F
    have hj := g.anchor_pos e G
    field_simp
    nlinarith [norm_nonneg (M e F G)]
  · rw [fee,hm e F hh G,norm_zero,zero_mul]
    have := g.pos G
    have := g.anchor_pos e G
    positivity

theorem Gauge.out (g : Gauge D w p B) (hm : Localized D M) (hc : 0 ≤ c)
    (ha : ∀ e, Both (adjusted g e (M e)) c) (F : Index ι) :
    ∑ e, ∑ G, fee w (M e) F G ≤ (16*c)*F.card := by
  have he (e : ι) : ∑ G, fee w (M e) F G ≤ if ¬Disjoint F (reach D e) then 2*c else 0 := by
    split
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((ha e).entry F) (by norm_num : (0:ℝ) ≤ 2))
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro G _
      have ht : w G / anchor w D e G ≤ 1 := (div_le_one (g.anchor_pos ..)).mpr
        (g.mono subset_union_left)
      exact (g.fee_le hm e F G).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) ht) (norm_nonneg _))
    · rename_i h
      have ht : F ∉ near D e := fun k => h (mem_filter.mp k).2
      simp [fee,hm e F ht]
  refine (sum_le_sum (fun e _ => he e)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hd : ((hits D F).card:ℝ) ≤ 8 * F.card := by exact_mod_cast degree g.reg.degree F
  change ((hits D F).card:ℝ)*(2*c) ≤ _
  nlinarith

theorem Gauge.inward (g : Gauge D w p B) (hm : Localized D M) (hc : 0 ≤ c)
    (ha : ∀ e, Both (adjusted g e (M e)) c) {G : Index ι} (hg : G.Nonempty) :
    ∑ e, ∑ F, fee w (M e) F G ≤ (2*c*B)*G.card := by
  have he (e : ι) :
      ∑ F, fee w (M e) F G ≤ 2 * (w G / w (Insert.insert e G)) * c := by
    refine (sum_le_sum (fun F _ => g.fee_le hm e F G)).trans ?_
    rw [← Finset.mul_sum]
    have hh : w (Insert.insert e G) ≤ anchor w D e G :=
      g.mono (insert_subset (mem_union_right _ (show e ∈ reach D e from mem_insert_self ..)) subset_union_left)
    have ht := g.pos G
    have hj := g.pos (Insert.insert e G)
    refine mul_le_mul ?_ ((ha e).back _) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht.le hj hh) (by norm_num)
  refine (sum_le_sum (fun e _ => he e)).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.tail G hg) (by norm_num : (0:ℝ) ≤ 2))
    hc).trans_eq (by ring)

end XY.Square.Walls
