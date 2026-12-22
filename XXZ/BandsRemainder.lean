module

public import XXZ.BandsRolle

/-!
# Sharp enough product bound for the five equally spaced nodes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

theorem remainder_early (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : |remainder x| ≤ 3/512 := by
  have h := hx.1
  have e := hx.2
  have h₁ : |x-3/4| ≤ 3/4 := by rw [abs_le]; constructor <;> linarith
  have h₂ : |x-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h₃ : |x*(x-1/4)*(x-1/2)| ≤ 1/64*(1/2) := by
    rcases le_total x (1/4) with h'|h'
    · rw [abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
      · rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x-1/8)]
      rw [abs_le]
      constructor <;> linarith
    rw [mul_assoc,abs_mul,mul_comm]
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
    · rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-3/8)]
    rw [abs_le]
    constructor <;> linarith
  rw [remainder,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num)) h₂
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem remainder_bound (hx : x ∈ Set.Icc (0:ℝ) 1) : |remainder x| ≤ 3/512 := by
  rcases le_total x (1/2) with h|h
  · exact remainder_early ⟨hx.1,h⟩
  have he : remainder x = -remainder (1-x) := by unfold remainder; ring
  rw [he,abs_neg]
  exact remainder_early ⟨sub_nonneg.mpr hx.2,by linarith only [h]⟩

theorem remainder_zero (hx : remainder x = 0) : ∃ i, x = knot i := by
  simp only [remainder,mul_eq_zero,sub_eq_zero] at hx
  rcases hx with (((h|h)|h)|h)|h
  · exact ⟨0,by norm_num [knot,h]⟩
  · exact ⟨1,by norm_num [knot,h]⟩
  · exact ⟨2,by norm_num [knot,h]⟩
  · exact ⟨3,by norm_num [knot,h]⟩
  exact ⟨4,by norm_num [knot,h]⟩

end XY.Square.Bands
