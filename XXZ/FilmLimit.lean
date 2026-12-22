module

public import XXZ.FilmComparison

/-!
# The strip comparison in the unrestricted thermodynamic pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open XY XY.Square

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {L : ℕ} {t K : ℝ}


variable {w : ℕ} [NeZero w]

theorem at_length (ht : 0 ≤ t) (hk : 0 ≤ K) (hl : Even (L+3)) (he : w * 2^k = L+3)
    {A B : Half (Slots (L+3)) Y}
    (ha : Controlled (root (coef t K)) A) (hb : Controlled (root (coef t K)) B)
    {ρ : Mat (Y × Grid w (L+3) × Y)} (hp : ρ.PosSemidef) (hr : ρ.trace = 1) :
    budget w L t K ≤ (ρ * (grow (line (coef t K) (L+3)) w).strip A B).trace := by
  have h := (comparison ht hk hl he ha hb).density hp
  rw [hr,mul_one,Matrix.trace_mul_comm] at h
  exact h

def large (w k : ℕ) := w*2^(k+2) - 3

theorem large_eq (k : ℕ) : w * 2^(k+2) = large w k + 3 := by
  have hw := NeZero.pos w
  have hh : 0 < (2:ℕ)^k := by positivity
  unfold large
  rw [pow_add,← mul_assoc]
  have : 0 < w*2^k := by positivity
  omega

theorem large_even (k : ℕ) : Even (large w k + 3) := by
  rw [← large_eq, pow_succ,← mul_assoc]
  exact even_two.mul_left _

theorem large_infty (w : ℕ) [NeZero w] : Tendsto (large w) atTop atTop := by
  have hh : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply tendsto_atTop_mono _ hh
  intro k
  have hw := NeZero.pos w
  have hk : 0 < (2:ℕ)^k := by positivity
  have hs := Nat.le_mul_of_pos_left (2^k) hw
  have h := large_eq (w := w) k
  rw [pow_add,← mul_assoc] at h
  omega

theorem pressure_limit {g : ℕ → ℝ} {a : ℝ}
    (hs : ∀ k, budget w (large w k) t K ≤ g (large w k + 3))
    (hg : Tendsto (fun m : ℕ => g m / m) atTop (𝓝 a)) :
    -4*(pressure t K (2*K) - K/2)*w ≤ a := by
  have hL := large_infty w
  have hN : Tendsto (fun k => large w k + 3) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ 3) hL
  have hp := (((box_pressure_limit t K (2*K)).comp hL).sub_const (K/2)).const_mul (-4)
  have he := (tendsto_const_nhds (x := 136*w*(∑ a, coef t K a))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN)
  have h := (hp.mul_const (w:ℝ)).sub he
  rw [sub_zero] at h
  apply le_of_tendsto_of_tendsto h (hg.comp hN)
  filter_upwards with k
  have hh := hs k
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  unfold budget at hh
  linarith only [hh]

end SquareBand.Film
