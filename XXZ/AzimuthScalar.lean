module

public import XXZ.WeaveLight

/-!
# Scalar inverse square root iteration with no singularity at zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

def inc (x : ℝ) := 1 + (1-x)/2
def gain (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => gain x n * inc (x*(gain x n)^2)
def mag (x : ℝ) (n : ℕ) := x * (gain x n)^2

theorem inc_unit (ha : 0 ≤ a) (hb : a ≤ 1) : 1 ≤ inc a ∧ inc a ≤ 2 := by
  unfold inc; constructor <;> linarith

theorem mag_step (a : ℝ) (n : ℕ) : mag a (n+1) = mag a n * (inc (mag a n))^2 := by
  rw [mag,gain,mul_pow,← mul_assoc]; rfl

theorem resid (a : ℝ) (n : ℕ) :
    1-mag a (n+1) = (1-mag a n)^2*(4-mag a n)/4 := by
  rw [mag_step,inc]; ring

theorem mag_nn (ha : 0 ≤ a) (n : ℕ) : 0 ≤ mag a n := mul_nonneg ha (sq_nonneg _)

theorem mag_le (ha : a ≤ 1) (n : ℕ) : mag a n ≤ 1 := by
  induction n with
  | zero => simpa [mag,gain]
  | succ n ih =>
    rw [← sub_nonneg,resid]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

theorem gain_ge (ha : 0 ≤ a) (hb : a ≤ 1) (n : ℕ) : 1 ≤ gain a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gain]
    exact one_le_mul_of_one_le_of_one_le ih (inc_unit (mag_nn ha _) (mag_le hb n)).1

theorem remain (ha : 0 ≤ a) (hb : a ≤ 1) (n : ℕ) :
    1-mag a n ≤ (1-a)^(2^n : ℕ) := by
  induction n with
  | zero => simp [mag,gain]
  | succ n ih =>
    rw [resid,pow_succ (2:ℕ),pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (sub_nonneg.mpr (mag_le hb n)) ih 2)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mag_nn ha n)) (sq_nonneg _)

theorem attenuate (ha : 0 ≤ a) (hb : a ≤ 1) (n : ℕ) :
    a*(1-mag a n) ≤ down n := by
  apply (mul_le_mul_of_nonneg_left (remain ha hb n) ha).trans
  rw [down,← one_div,le_div_iff₀' (by positivity),← mul_assoc]
  have he := one_add_mul_le_pow (show -2 ≤ a by linarith) (2^n:ℕ)
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  apply (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans he)
    (pow_nonneg (sub_nonneg.mpr hb) _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hb)) (by nlinarith)

end XY.Square.Azimuth
