module

public import XXZ.BandsRule
public import XXZ.BandsFilters

/-!
# A verified 17-node quadrature estimate for each odd harmonic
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

theorem mark_range (j : Mark) : mark j ∈ Set.Icc (0:ℝ) 1 := by
  have h : (j.val:ℝ) ≤ 16 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [mark,Set.mem_Icc]
  constructor <;> [positivity; linarith]

theorem rate_small (hm : 64 ≤ m) {k : ℤ} (hk : k.natAbs ≤ 5) : |rate m k| ≤ 1/4 := by
  have hx : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hy : (k.natAbs:ℝ) ≤ 5 := by exact_mod_cast hk
  rw [rate,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,div_le_iff₀ (by linarith : (0:ℝ) < m)]
  linarith only [mul_le_mul_of_nonneg_left hy pi_pos.le,pi_lt_d2,hx]

theorem ExactRule.estimate {i : Tap} {u : Mark → ℝ} (hu : ExactRule i u) (a : ℝ)
    (hb : |b| ≤ 1/4) :
    |average i (cosine a b) - rule u (cosine a b)| ≤ 1/10^21 := by
  have he x (hx : x ∈ Set.Icc (0:ℝ) 1) := taylorLine_error a b 16 hx
  have hc : Continuous (taylorLine a b 16) := by unfold taylorLine; fun_prop
  have ht := average_diff i (cosine_smooth a b 0).continuous hc he
  have hr := rule_bound hu (by positivity : (0:ℝ) ≤ |b|^(16+1)/Nat.factorial 16)
    (f:=cosine a b) (g:=taylorLine a b 16) (fun j => he _ (mark_range j))
  have hx : average i (taylorLine a b 16) = rule u (taylorLine a b 16) :=
    hu.monomial (fun k => b^k * iteratedDeriv k cos a / k.factorial)
  rw [hx] at ht
  refine (abs_sub_le _ (rule u (taylorLine a b 16)) _).trans ?_
  rw [abs_sub_comm (rule u (taylorLine a b 16))]
  have hh := pow_le_pow_left₀ (abs_nonneg b) hb 17
  apply (add_le_add ht hr).trans
  norm_num [Nat.factorial] at hh ⊢
  linarith only [hh]

theorem ExactRule.line {i : Tap} {u : Mark → ℝ} (hu : ExactRule i u)
    (hm : 64 ≤ m) {k : ℤ} (hk : k.natAbs ≤ 5) (I : ℕ) :
    |line m I i k - ∑ j, u j * harm k (stretch m I (mark j))| ≤ 1/10^21 := by
  have h := hu.estimate (arc m I k) (rate_small hm hk)
  simpa only [Bands.line,average,rule,harm_stretch] using h

theorem line_bound (m I : ℕ) (i : Tap) (k : ℤ) : |line m I i k| ≤ 1 :=
  average_le (f:=fun x => harm k (stretch m I x)) i (by unfold harm stretch; fun_prop)
    (fun _ _ => harm_bounds ..)

end XY.Square.Bands
