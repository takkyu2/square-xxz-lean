module

public import XXZ.BandsProjection

/-!
# Reflection credits are positive for every ground vector on large even tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Rays

open Finset Factor Ledger Dots

variable {L n m i j u v : ℕ} {t K a b : ℝ} {ψ : Wave (Site L)} {F : Harmonics} {k : Slot}

theorem channel_wave (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (k : Slot) (b : Bool) (s : Fin 35 → ℝ) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      0 ≤ (-1:ℝ)^level k * rowForm (level k) b (fun i : Fin 35 => atPoint i) s
        (spatial hg a (channel k)) := by
  by_cases h : k.val < 3
  · simp only [level,channel,ite_eq_left h]
    exact power_row ht hk ha _ b _ s
  simp only [level,channel,ite_eq_right h,pow_zero,one_mul]
  exact pole_row ht hk ha (by linarith only [frequency_bound (k:=k) (by omega)]) b _ s

theorem channel_contrib (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (k : Slot) (b : Bool) (A : Rows) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      0 ≤ (-1:ℝ)^level k * contribution (level k) b A (spatial hg a (channel k)) := by
  have h := eventually_all.mpr (fun p : Fin 16 =>
    channel_wave ht hk ha k b (fun i => component A p i))
  filter_upwards [h] with L hl hL ψ hg
  rw [contribution,← Fin.sum_univ_eq_sum_range,mul_left_comm,mul_sum]
  exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => hl p hL hg)

theorem positive (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (k : Slot) (A B : Rows) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      0 ≤ credit k A B (spatial hg a (channel k)) := by
  filter_upwards [channel_contrib ht hk ha k false A,channel_contrib ht hk ha k true B]
    with L h₁ h₂ hl ψ hg
  rw [credit,mul_add]
  exact add_nonneg (h₁ hl hg) (h₂ hl hg)

def compare (C V : Chart) (k : Slot) (A B : Rows) :=
  closed (sumR (sumR (invoiceRow V k) (posted k A B)) (mulR (-1) (invoiceRow C k)))

theorem compares {C V : Chart} {A B : Rows} (hc : compare C V k A B) (hf : SquareSym F) :
    unitPrice * program V k F + credit k A B F = unitPrice * program C k F := by
  have hm := ((means_invoice V k F).add (means_credit hf k A B)).add
    ((means_invoice C k F).mul (-1))
  have hr := hm.done hc
  simp only [Int.cast_neg,Int.cast_one] at hr
  linarith only [hr]

end XY.Square.Bands.Rays
