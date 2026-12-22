module

public import XXZ.DecayW
public import XXZ.Infrared

/-!
# Averaging a thin line by the uniform gradient estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


def long (j : Fin m ↪ Cell) (f : Cell → ℝ) (z : Cell) := ∑ i, f (j i + z)

theorem long_step {f : Cell → ℝ} (hd : Instrument.Bound f D) (hu : D ≤ 1)
    (j : Fin m ↪ Cell) (z : Cell) (b : Bool) :
    long j f z ≤ long j f (z + step b) + Real.sqrt m := by
  let i : Unit ↪ Cell := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
  let l := j.trans (Equiv.addRight z).toEmbedding
  have he : Instrument.edgeSum f b i l (fun _ => 1) (fun _ => 1) =
      long j f z - long j f (z + step b) := by
    simp only [Instrument.edgeSum,Fintype.sum_unique,one_mul,long,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    change f (j x + z - 0) - f (j x + z + step b - 0) = _
    rw [sub_zero,sub_zero,add_assoc]
  have hh := hd b i l (fun _ => 1) (fun _ => 1)
  rw [he] at hh
  simp only [one_pow,sum_const,card_univ,Fintype.card_unit,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_one,mul_one] at hh
  have hv := Real.le_sqrt_of_sq_le (hh.trans (mul_le_of_le_one_left (by positivity) hu))
  linarith

theorem long_walk {f : Cell → ℝ} (hd : Instrument.Bound f D) (hu : D ≤ 1)
    (j : Fin m ↪ Cell) (z : Cell) (b : Bool) (r : ℕ) :
    long j f z ≤ long j f (z + r • step b) + r*Real.sqrt m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    linarith [long_step hd hu j (z+r • step b) b]

theorem long_square {f : Cell → ℝ} (hd : Instrument.Bound f D) (hu : D ≤ 1)
    (j : Fin m ↪ Cell) (L : ℕ) (v : Site L) :
    (∑ i, f (j i)) ≤ (∑ i, f (j i + liftSite L v)) + 2*(L+3:ℝ)*Real.sqrt m := by
  have ha := long_walk hd hu j 0 false v.1.val
  have hb := long_walk hd hu j (v.1.val • step false) true v.2.val
  have he : v.1.val • step false + v.2.val • step true = liftSite L v := by
    ext <;> simp [step,liftSite]
  rw [zero_add] at ha
  rw [he] at hb
  have hl : (v.1.val:ℝ) + v.2.val ≤ 2*(L+3:ℝ) := by
    have hx := ZMod.val_lt v.1
    have hy := ZMod.val_lt v.2
    exact_mod_cast (show v.1.val + v.2.val ≤ 2*(L+3) by omega)
  have hh : long j f 0 = ∑ i, f (j i) := by simp [long]
  rw [hh] at ha
  change _ ≤ long j f (liftSite L v) + _
  linarith [mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (m:ℝ))]

end XY.Square.Decay
