module

public import XXZ.DecayGram

/-!
# Inverse-length bound for the transverse square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


def budget (t K : ℝ) := Instrument.strength false t K / (4*Instrument.weight false t K)

theorem budget_le (hr : Zone t K) : budget t K ≤ 1 := by
  have hp := hr.pos
  simp only [budget,Instrument.strength,Instrument.weight,Bool.false_eq_true,ite_false]
  rw [div_le_iff₀ (by positivity)]
  linarith [hr.bound, le_abs_self K]

theorem k_le (hw : Local ω) (x : Cell) : k ω x ≤ 1 := by
  have h (b c : Bool) := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (hw.bound [(0,b),(x,c)]))
  simp only [k,spatialW,Complex.sub_re,Complex.add_re]
  linarith [h true true,h true false,h false true,h false false]

theorem square_decay (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (L : ℕ) :
    (L+3:ℝ) * XY.sample L (k ω) ≤ 2 := by
  have hh := Instrument.Bound.square (gradient hr hk hw) (gram hw.1)
    (by omega) (Instrument.site_inside L) (Instrument.site_card L)
  rw [weight_zero hr hk hw hm,sub_zero,square_eq,← Gram.sample_window, Nat.cast_add,Nat.cast_ofNat,
    le_div_iff₀ (by positivity)] at hh
  have he : Real.sqrt (budget t K) ≤ 1 := Real.sqrt_le_one.mpr (budget_le hr)
  unfold budget at he
  linarith

theorem square_point (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (L : ℕ) (x : Cell) :
    Real.sqrt (L+3:ℝ) * ∑ v, k ω (x + liftSite L v) ≤ 2 * volume L := by
  let i : Unit ↪ Cell := ⟨fun _ => -x,fun _ _ _ => Subsingleton.elim ..⟩
  have hg := (gram hw.1).compare i (liftSite L) (volume L) (Real.sqrt (L+3:ℝ))
  have he : Gram.cross (k ω) i i = k ω 0 := by
    simp only [Gram.cross,Fintype.sum_unique,sub_self]
  have hf : Gram.cross (k ω) i (liftSite L) = ∑ v, k ω (x + liftSite L v) := by
    simp only [Gram.cross,Fintype.sum_unique]
    apply sum_congr rfl
    intro v _
    exact congrArg (k ω) (show liftSite L v - -x = x + liftSite L v by abel)
  rw [he,hf,Real.sq_sqrt (by positivity)] at hg
  have hl := square_decay hr hk hw hm L
  have hv := volume_pos L
  rw [Gram.sample_eq,← mul_div_assoc,div_le_iff₀ (by positivity)] at hl
  apply le_of_mul_le_mul_left _ hv
  linarith only [hg,hl,mul_le_mul_of_nonneg_left (k_le hw.1.1 0) (sq_nonneg (volume L)),
    sq_nonneg (volume L)]

end XY.Square.Decay
