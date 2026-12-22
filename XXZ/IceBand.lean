module

public import XXZ.IceDeal

/-!
# Uniform component selection over a whole range of easy-axis couplings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {κ m e b δ : ℝ}

theorem rising (R : ℕ) : Tendsto (fun l => (side R l:ℝ)) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const
    (show 0 < ((R+3:ℕ):ℝ) by positivity)
  simpa only [side,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem resolution (he : 2*e < m) :
    ∃ k : ℕ, 1/((2^k:ℕ):ℝ)+2*e < m := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(m-2*e)) (by norm_num : (1:ℝ)<2)
  refine ⟨k,?_⟩
  rw [← lt_sub_iff_add_lt,Nat.cast_pow,Nat.cast_ofNat,div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by linarith)] at hk
  simpa only [mul_comm] using hk

theorem scope (h : Cusp.Base t κ m) (hp : Precision m e) (he : 2*e < m) :
    ∀ᶠ R : ℕ in atTop, ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧
      ∀ᶠ l : ℕ in atTop, ∀ K, Cusp.Band t κ δ K →
        1 ≤ (K-2*t)*(side R l:ℝ)^2 → Calm t K m e c (side R l) := by
  filter_upwards [Sleet.choice h hp.pos] with R hR
  obtain ⟨b,δ,p⟩ := hR
  obtain ⟨k,hk⟩ := resolution he
  let q : ℕ := 2^k
  have hb := p.pos
  have hm := tests_pos q
  refine ⟨δ,b/2/(64*tests q),p.band,p.cap,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,(rising R).eventually
    (eventually_ge_atTop (128*(tests q+2)/(b/2)))] with l hl hs
  intro K hK hu
  refine calm h.pos p hK hu hp hk (dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _) ?_
  rw [mul_comm (b/2),← div_le_iff₀ (by positivity)]
  exact hs

end XY.Square.Ice
