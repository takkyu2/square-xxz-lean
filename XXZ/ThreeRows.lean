module

public import XXZ.ThreeMoment

/-!
# Averaging the third moment costs three factors of the row standard deviation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Three

open Upper Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C P : Op X}
  {i j k : X} {a b c : Bool} {q r s t : ℝ}
  {T S U V : Finset X} {D : ℝ}

def avg (S : Finset X) (f : X → ℝ) := (∑ i ∈ S, f i)/(S.card:ℝ)

section
omit [Fintype X]

theorem avg_const (hs : S.Nonempty) (t : ℝ) : avg S (fun _ => t) = t := by
  have hh : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [avg,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hh]

theorem avg_sub (S : Finset X) (f g : X → ℝ) :
    avg S (fun i => f i - g i) = avg S f - avg S g := by rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_mul (S : Finset X) (a : ℝ) (f : X → ℝ) :
    avg S (fun i => a*f i) = a*avg S f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_le (hs : S.Nonempty) {f : X → ℝ} (hh : ∀ i ∈ S, f i ≤ r) : avg S f ≤ r := by
  exact (div_le_div_of_nonneg_right (sum_le_sum hh) (Nat.cast_nonneg (α:=ℝ) _)).trans_eq
    (avg_const hs r)

theorem avg_abs_le {f g : X → ℝ} (hh : ∀ i ∈ S, |f i| ≤ g i) : |avg S f| ≤ avg S g := by
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum hh)) (by positivity)

theorem avg_abs (hs : S.Nonempty) {f : X → ℝ} (hh : ∀ i ∈ S, |f i| ≤ r) : |avg S f| ≤ r :=
  (avg_abs_le hh).trans_eq (avg_const hs r)

end

structure Rows (ψ : Wave X) (q : ℝ) (T S : Finset X) : Prop where
  nonempty : S.Nonempty
  sub : S ⊆ T
  row : ∀ i ∈ T, ∑ j ∈ S, link ψ i j ≤ S.card*q^2

theorem Rows.root (h : Upper.Law ψ) (hr : Plain ψ) (hs : Rows ψ q T S)
    (hq : 0 ≤ q) (hi : i ∈ T) : avg S (fun j => √(link ψ i j)) ≤ q := by
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun j => √(link ψ i j))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Real.sq_sqrt (link_nonneg h hr i _)] at hh
  apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hs.nonempty : (0:ℝ) < S.card)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left (hs.row _ hi) (Nat.cast_nonneg _)).trans_eq (by ring))

theorem Rows.dual (h : Upper.Law ψ) (hr : Plain ψ) (hs : Rows ψ q T S)
    (hi : i ∈ T) (hj : j ∈ T) : avg S (fun k => √(link ψ i k)*√(link ψ j k)) ≤ q^2 := by
  have hh (k : X) (_ : k ∈ S) : √(link ψ i k)*√(link ψ j k) ≤ (link ψ i k + link ψ j k)/2 := by
    nlinarith only [sq_nonneg (√(link ψ i k)-√(link ψ j k)),Real.sq_sqrt (link_nonneg h hr i k),
      Real.sq_sqrt (link_nonneg h hr j k)]
  apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hs.nonempty : (0:ℝ) < S.card)).mpr
  apply (sum_le_sum hh).trans
  rw [← sum_div,sum_add_distrib]
  linarith only [hs.row _ hi,hs.row _ hj]

end XY.Square.Three
