module

public import XXZ.WeaveRange

/-!
# Dyadic recursion with a bounded overhead for multiplying two width estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}

def Amplifies (g : Point × Point → ℝ) (R : Point → Finset Point) (N M J v k : ℕ) :=
  ∀ e, 0 < e → e ≤ k → ∀ t : ℝ, 0 ≤ t → Spread g N R (2^(e/M)) t →
    Spread g N R (2^e) (t*((2:ℝ)^(v+(e/M)/J)*t))

theorem triple (hM : 3^16 ≤ M) (he : 0 < e) :
    3*(e/M) ≤ e ∧ e/M < e := by
  have h₁ := (Nat.mul_le_mul_right (e/M) (show 3 ≤ M by omega)).trans (Nat.mul_div_le e M)
  omega

theorem overhead (hM : 3^16 ≤ M) (he : 0 < e) (hb : b^16 ≤ if e/M = 0 then 1 else 3^16*(e/M)) :
    (3*b)^16 ≤ if e = 0 then 1 else 3^16*e := by
  rw [ite_eq_right he.ne',mul_pow]
  apply Nat.mul_le_mul_left
  apply hb.trans
  by_cases h : 0 < e/M
  · rw [ite_eq_right h.ne']
    exact ((Nat.mul_le_mul_right _ hM).trans (Nat.mul_div_le e M))
  rw [ite_eq_left (Nat.eq_zero_of_not_pos h)]
  exact he

theorem depth (hg : ∀ z, 0 ≤ g z) (hM : 3^16 ≤ M) (hJ : 0 < J)
    (hs : Spread g N R 1 ((2:ℝ)^v)) (hh : Amplifies g R N M J v k) (he : e ≤ k) :
    ∃ b : ℕ, 1 ≤ b ∧ b^16 ≤ (if e = 0 then 1 else 3^16*e) ∧ Spread g N R (2^e) ((2:ℝ)^(b*v+e/J)) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases h : e = 0
    · subst e
      exact ⟨1,by decide,by norm_num,by simpa using hs⟩
    have h₀ := Nat.pos_of_ne_zero h
    obtain ⟨h₁,h₂⟩ := triple hM h₀
    obtain ⟨b,hd,hb,ht⟩ := ih _ h₂ (h₂.le.trans he)
    refine ⟨3*b,by omega,overhead hM h₀ hb,(hh _ h₀ he _ (by positivity) ht).mono hg ?_⟩
    rw [← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    have h₃ : 3*((e/M)/J) ≤ e/J := (Nat.le_div_iff_mul_le hJ).mpr
      (by rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans h₁)
    have h₄ := Nat.le_mul_of_pos_left v hd
    rw [Nat.mul_assoc]
    omega

theorem compress (hJ : 0 < J) (hz : 0 < z) (hu : (J*3)^16 ≤ z^6)
    (hb : b^16 ≤ 3^16*z^10) : b*z^9 ≤ z^10/J := by
  have he : (J*b)^16 ≤ z^16 := by
    rw [mul_pow,show z^16 = z^6*z^10 by ring]
    apply (Nat.mul_le_mul_left _ hb).trans
    rw [← Nat.mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_right _ hu
  have h₁ : J*b ≤ z := le_of_pow_le_pow_left₀ (by decide) hz.le he
  rw [Nat.le_div_iff_mul_le hJ,mul_comm _ J,← mul_assoc]
  exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)

theorem dyadic (hg : ∀ z, 0 ≤ g z) (hM : 3^16 ≤ M) (hJ : 0 < J)
    (hz : 0 < z) (hu : (J*3)^16 ≤ z^6)
    (hs : Spread g N R 1 ((2:ℝ)^(z^9))) (hh : Amplifies g R N M J (z^9) (z^10)) :
    Spread g N R (2^(z^10)) ((2:ℝ)^(z^10/J+z^10/J)) := by
  obtain ⟨b,-,hb,ht⟩ := depth hg hM hJ hs hh le_rfl
  rw [ite_eq_right (show z^10 ≠ 0 by positivity)] at hb
  exact ht.mono hg (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_right (compress hJ hz hu hb) _))

end XY.Square.Weave
