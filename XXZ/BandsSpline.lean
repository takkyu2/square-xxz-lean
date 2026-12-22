module

public import XXZ.BandsRemainder
public import XXZ.BandsFifth
public import XXZ.BandsTaylor

/-!
# Uniform quartic interpolation estimate for translated harmonics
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

theorem cosine_error {c : Tap → ℝ} (he : ∀ i, casteljau c (knot i) = cosine a b (knot i))
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |cosine a b x - casteljau c x| ≤ (|b|/4)^5/20 := by
  by_cases h : remainder x = 0
  · obtain ⟨i,rfl⟩ := remainder_zero h
    rw [he,sub_self,abs_zero]
    positivity
  let d := (cosine a b x - casteljau c x) / remainder x
  have hd : d * remainder x = cosine a b x - casteljau c x := div_mul_cancel₀ _ h
  have hz : ∃ t, iteratedDeriv 5 (cosine a b - corrected c d) t = 0 := by
    refine roots_six ((cosine_smooth a b _).sub (corrected_smooth c d)) ?_ h ?_
    · intro i
      simp only [Pi.sub_apply,corrected,he,remainder_knot,mul_zero,add_zero,sub_self]
    rw [Pi.sub_apply,corrected,hd]
    ring
  obtain ⟨t,ht⟩ := hz
  rw [iteratedDeriv_sub (cosine_smooth a b _).contDiffAt (corrected_smooth c d).contDiffAt,
    corrected_deriv,sub_eq_zero] at ht
  have hu := cosine_norm a b 5 t
  rw [ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 120)] at hu
  rw [← hd,abs_mul]
  refine (mul_le_mul_of_nonneg_left (remainder_bound hx) (abs_nonneg d)).trans ?_
  linarith only [hu]

def rate (m : ℕ) (k : ℤ) := π*k/m
def arc (m I : ℕ) (k : ℤ) := rate m k * I
def slack (m : ℕ) (k : ℤ) := (22*(k.natAbs:ℝ)/(28*m))^5/20

theorem harm_stretch (m I : ℕ) (k : ℤ) (x : ℝ) :
    harm k (stretch m I x) = cosine (arc m I k) (rate m k) x := by
  unfold harm cosine arc rate stretch
  congr 1
  ring

theorem rate_bound (m : ℕ) (k : ℤ) : (|rate m k|/4)^5/20 ≤ slack m k := by
  have ht : π ≤ 22/7 := by linarith only [Real.pi_lt_d20]
  have hh : |rate m k|/4 ≤ 22*(k.natAbs:ℝ)/(28*m) := by
    rw [rate,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),
      ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    apply le_trans (b:=((22/7)*(k.natAbs:ℝ)/m)/4)
    · gcongr
    exact le_of_eq (by ring)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 5) (by norm_num)

end XY.Square.Bands
