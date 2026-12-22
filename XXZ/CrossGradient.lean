module

public import XXZ.CrossLimit

/-!
# A quantitative gradient bound at every ordered XY parameter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.PairDrive

open Finset Matrix Selection Pulse.Iso

variable {t μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t 0 μ} {a : Series t 0 μ ω}
  {ψ v : Wave (Site L)} {I O : Type} [Fintype I] [Fintype O]

open Instrument Decay

def budget (t μ : ℝ) := 8*Near.magnitude t 0 μ / (t*(M t 0 μ)^2)

theorem zone (ht : 0 < t) : Zone t 0 := ⟨ht,by rw [abs_zero]; positivity⟩

theorem bound (ht : 0 < t) (hp : 0 < M t 0 μ) (hw : Minimizes t 0 μ ω)
    (hm : transverse ω = M t 0 μ) : Bound (k ω) (budget t μ) := by
  obtain ⟨a,ha,_⟩ := even_series ht (zone ht).bound hw hm
  intro I O _ _ b i j u w
  let z := edgeSum (k ω) b i j u w
  let y := ∑ x, (w x)^2
  have hy : 0 ≤ y := sum_nonneg fun _ _ => sq_nonneg _
  change z^2 ≤ _ * y
  by_cases hz : y = 0
  · have he (x) : w x = 0 := by
      have hh := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (w z))).mp hz x (mem_univ _)
      exact eq_zero_of_pow_eq_zero hh
    simp [z,edgeSum,he,hz]
  have hy' : 0 < y := hy.lt_of_ne (Ne.symm hz)
  have he := infinite ha ht b i j (fun x => y*u x) (fun x => (M t 0 μ*z)*w x)
  have ho : edgeSum (k ω) b i j (fun x => y*u x) (fun x => (M t 0 μ*z)*w x) =
      y*(M t 0 μ*z)*z := by
    conv_rhs => rhs; unfold z
    simp only [edgeSum,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ho,Upper.max_value (show ω ∈ Upper.top t 0 μ from ⟨hw,hm⟩),Complex.ofReal_re] at he
  simp only [mul_pow,← mul_sum] at he
  change _ ≤ _ + _ * (_ * y) at he
  unfold budget
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hy'
  linarith only [he]

theorem square (ht : 0 < t) (hp : 0 < M t 0 μ) (hw : Minimizes t 0 μ ω)
    (hm : transverse ω = M t 0 μ) (L : ℕ) :
    (L+3:ℝ) * XY.sample L (k ω) ≤ 2 * Real.sqrt (budget t μ) := by
  have h : Bound (k ω) (budget t μ) := bound ht hp hw hm
  have h0 : Gram.weight (k ω) = 0 :=
    tendsto_nhds_unique (h.limit (gram hw.1)) (tends_zero (zone ht) hw hm)
  have hh := h.square (gram hw.1) (by omega) (site_inside L) (site_card L)
  rw [h0,sub_zero,square_eq,← Gram.sample_window,Nat.cast_add,Nat.cast_ofNat,
    le_div_iff₀ (by positivity)] at hh
  linarith only [hh,Real.sqrt_nonneg (budget t μ)]

end XY.Square.PairDrive
