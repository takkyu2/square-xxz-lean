module

public import XXZ.FaultFlux

/-!
# A localized correction to the independent-set kinetic inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {u w : Height (Edge L)} {p B m : ℝ} {s r : ℝ}

theorem damage_le (hu : ∀ F, u F ≠ 0 → Represents F m) :
    damage u ≤ 4*(units u - m*lengthSq u) := by
  simp only [damage,units,lengthSq,Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro F _
  by_cases h : u F = 0
  · simp [h]
  linarith only [mul_le_mul_of_nonneg_right (distance_le (hu F h)) (sq_nonneg (u F))]

theorem damage_pos (u : Height (Edge L)) : 0 ≤ damage u :=
  sum_nonneg fun _ _ => by positivity

theorem measured (u : Height (Edge L)) (r : ℝ) (f : Height (Edge L)) :
    weighed (fun F => r*f F) u = r*weighed f u := by
  simp only [weighed,Finset.mul_sum,mul_assoc]

namespace Gauge

theorem outbound (g : Gauge boundary w p B) (hz : u ∅ = 0) (hs : 0 < s) :
    bill (depart w) u ≤ s⁻¹*(48*damage u) + s*(6*B*units u) := by
  have hd (e : Edge L) (F G : Index (Edge L)) : 0 ≤ depart w e F G ∧
      depart w e F G ≤ toll w e F G := by
    unfold depart
    have hh : 0 ≤ toll w e F G := g.nn _ _ _
    split <;> simp [hh]
  have hu := bill_bound (u := u) (A := depart w)
    (d := fun F => 48*(loss F).card) (b := fun G => 6*B*G.card)
    (fun e F G => (hd e F G).1) (inv_nonneg.mpr hs.le) hs.le (inv_mul_cancel₀ hs.ne').ge
    (fun F _ => g.out_small F) (fun G hG => (sum_le_sum fun e _ =>
      sum_le_sum fun F _ => (hd e F G).2).trans (by
        have hn : G.Nonempty := nonempty_iff_ne_empty.mpr (fun h => hG (h ▸ hz))
        simpa only [toll,cash,show (2:ℝ)*3 = 6 by norm_num] using
          g.inward (.base boundary) (by norm_num : (0:ℝ) ≤ 3) g.base_cost hn))
  rw [measured _ 48 (fun F => (loss F).card),measured _ (6*B) (fun F => F.card)] at hu
  exact hu

theorem inbound (g : Gauge boundary w p B) (u : Height (Edge L)) (hs : 0 < s) :
    bill (arrive w) u ≤ s*(48*units u) + s⁻¹*(48*damage u) := by
  have hd (e : Edge L) (F G : Index (Edge L)) : 0 ≤ arrive w e F G ∧
      arrive w e F G ≤ toll w e F G := by
    unfold arrive
    have hh : 0 ≤ toll w e F G := g.nn _ _ _
    split <;> simp [hh]
  have hu := bill_bound (u := u) (A := arrive w)
    (d := fun F => 48*F.card) (b := fun G => 48*(loss G).card)
    (fun e F G => (hd e F G).1) hs.le (inv_nonneg.mpr hs.le) (mul_inv_cancel₀ hs.ne').ge
    (fun F _ => (sum_le_sum fun e _ => sum_le_sum fun G _ => (hd e F G).2).trans (by
      simpa only [toll,cash,show (16:ℝ)*3 = 48 by norm_num] using
        g.out (.base boundary) (by norm_num : (0:ℝ) ≤ 3) g.base_cost F))
    (fun G _ => g.in_small G)
  rw [measured _ 48 (fun F => F.card),measured _ 48 (fun F => (loss F).card)] at hu
  exact hu

theorem total (g : Gauge boundary w p B) (hu : ∀ F, 0 ≤ u F) (hz : u ∅ = 0) (hs : 0 < s) :
    bill (toll w) u ≤ p * ∑ R, travel (strand u R) + s*(48+6*B)*units u + 96*s⁻¹*damage u := by
  have hl := bill_mono hu g.cover
  rw [bill_add,bill_add,bill_scale,legal_bill] at hl
  linarith only [hl,g.outbound hz hs,g.inbound u hs]

end Gauge

def HardBound (L : ℕ) (r : ℝ) : Prop :=
  ∀ v : RealWave L, (∀ σ, 0 ≤ v σ) → Supported v → travel v ≤ (r/4)*burden v

theorem Gauge.bill_le (g : Gauge boundary w p B) (hu : ∀ F, 0 ≤ u F) (hz : u ∅ = 0)
    (hr : 0 ≤ r) (ha : HardBound L r) (hs : 0 < s) :
    bill (toll w) u ≤ (p*r/4 + s*(48+6*B))*units u + (p*r/4 + 96*s⁻¹)*damage u := by
  have hh := sum_le_sum (s := univ) fun R _ => ha (strand u R) (strand_nn hu R) (strand_clean u R)
  rw [← Finset.mul_sum] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left (burden_bound u) (by positivity))
  linarith only [g.total hu hz hs,mul_le_mul_of_nonneg_left hb (zero_le_one.trans g.half)]

end XY.Square.Walls
