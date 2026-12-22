module

public import XXZ.NearPole

/-!
# Recovering smeared spectral information inside a time window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Real

variable {X : Type} [Fintype X] {c p e : X → ℝ} {N a u z v d : ℝ}

theorem pole_bound (hc : ∑ i, |c i| ≤ 1) (he : ∀ i, 0 ≤ e i)
    (hN : 1 ≤ N) (hs : ∀ r ∈ Set.Icc 0 (N^3), |∑ i, c i * sin (r * e i)| ≤ exp (-N))
    (ha : 1/N^2 ≤ a) :
    |∑ i, c i * (e i / (a^2+e i^2))| ≤ 3*N^3*exp (-N) := by
  have hn : 0 < N := by linarith
  have hap : 0 < a := lt_of_lt_of_le (by positivity) ha
  let f := fun r => ∑ i, c i * tail a (e i) r
  let g := fun r => -exp (-a*r) * ∑ i, c i * sin (r*e i)
  have hd (r : ℝ) : HasDerivAt f (g r) r := by
    have hi := HasDerivAt.fun_sum (u := univ) fun i _ => (dtail hap (e i) r).const_mul (c i)
    simpa only [g,f,mul_sum,mul_left_comm (c _)] using hi
  have hb : |f (N^3) - f 0| ≤ exp (-N) * N^3 := by
    have hu := along (show 0 ≤ N^3 by positivity) (fun r _ => hd r)
      (a := exp (-N)) (by
        intro r hr
        simp only [g,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
        apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr ?_)).trans (hs r hr)
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hap.le) hr.1)
    simpa using hu
  have ht : |f (N^3)| ≤ exp (-N) * (2*N^2) := by
    have he' : exp (-a*N^3) ≤ exp (-N) := by
      rw [exp_le_exp,neg_mul,neg_le_neg_iff]
      apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ N^3))
      field_simp
      exact le_rfl
    have hr : 2/a ≤ 2*N^2 := by
      rw [div_le_iff₀ hap]
      rw [div_le_iff₀ (by positivity)] at ha
      linarith
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ i, |c i| * (exp (-N) * (2*N^2)))
    · refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((tail_bound hap (he i) _).trans
        (mul_le_mul he' hr (by positivity) (by positivity))) (abs_nonneg _)
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) hc
  have hf : f 0 = ∑ i, c i * (e i / (a^2+e i^2)) := by simp [f,tail]
  rw [← hf]
  have ho := pow_le_pow_right₀ hN (by decide : 2 ≤ 3)
  linarith only [hb,ht,abs_sub_abs_le_abs_sub (f 0) (f (N^3)),
    abs_sub_comm (f 0) (f (N^3)),mul_le_mul_of_nonneg_right ho (exp_pos (-N)).le]

theorem filtered (hc : ∑ i, |c i| ≤ 1) (he : ∀ i, 0 ≤ e i)
    (hN : 1 ≤ N) (hs : ∀ r ∈ Set.Icc 0 (N^3), |∑ i, c i * sin (r * e i)| ≤ exp (-N)) :
    |(∑ i, c i * angle (e i) N) - (∑ i, c i * angle (e i) (1/N^2))| ≤ 360/N := by
  have hn : 0 < N := by linarith
  have h₀ : 1/N^2 ≤ N := by
    rw [div_le_iff₀ (by positivity),← pow_succ']
    exact one_le_pow₀ hN
  have h₁ : 3*N^3*exp (-N)*(N-1/N^2) ≤ 360/N := by
    apply (mul_le_mul_of_nonneg_left (sub_le_self N
      (show 0 ≤ 1/N^2 by positivity)) (by positivity : 0 ≤ 3*N^3*exp (-N))).trans
    rw [exp_neg]
    have hp := pow_div_factorial_le_exp N hn.le 5
    norm_num [Nat.factorial] at hp
    field_simp
    linarith only [hp]
  refine le_trans (along (f := fun a => ∑ i, c i * angle (e i) a)
    (g := fun a => ∑ i, c i * (e i / (a^2+e i^2))) h₀ ?_
    (fun _ ha => pole_bound hc he hN hs ha.1)) h₁
  intro a ha
  have hu : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  exact HasDerivAt.fun_sum fun i _ => (dangle hu (e i)).const_mul (c i)

theorem extract (hp : ∑ i, p i = 1) (hc : ∀ i, |c i| ≤ p i) (he : ∀ i, 0 ≤ e i)
    (hN : 1 ≤ N) (hs : ∀ r ∈ Set.Icc 0 (N^3), |∑ i, c i * sin (r * e i)| ≤ exp (-N)) :
    |∑ i, c i| ≤ (361 + ∑ i, p i * e i)/N + 6 * ∑ i, p i * exp (-N*e i) := by
  have hn : 0 < N := by linarith
  have hu (i : X) := (abs_nonneg (c i)).trans (hc i)
  have hh := filtered ((sum_le_sum fun i _ => hc i).trans hp.le) he hN hs
  have hl : |∑ i, c i * angle (e i) (1/N^2)| ≤ 1/N + 6 * ∑ i, p i * exp (-N*e i) := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ i, p i * (1/N + 6 * exp (-N*e i)))
    · refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hc i) (low_angle hn (he i)) (abs_nonneg _) (hu i)
    simp only [mul_add, mul_left_comm (p _) 6, sum_add_distrib,← sum_mul,← mul_sum,hp,one_mul]
    exact le_rfl
  have hr : |∑ i, c i * arctan (e i / N)| ≤ (∑ i, p i * e i)/N := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    have ht := div_nonneg (he i) hn.le
    rw [abs_mul,abs_of_nonneg (arctan_nonneg.mpr ht),mul_div_assoc]
    exact mul_le_mul (hc i) (arctan_le_self ht) (arctan_nonneg.mpr ht) (hu i)
  let f := fun a => ∑ i, c i * angle (e i) a
  have ha : |∑ i, c i| ≤ |(f N - f (1/N^2) + f (1/N^2)) + ∑ i, c i * arctan (e i / N)| := by
    rw [sub_add_cancel]
    simp only [f,angle,mul_sub,sum_sub_distrib,sub_add_cancel,← sum_mul,abs_mul,
      abs_of_pos (show 0 < π/2 by positivity)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [pi_gt_three])
  apply ha.trans
  apply (abs_add_le ..).trans
  refine (add_le_add ((abs_add_le ..).trans (add_le_add hh hl)) hr).trans ?_
  apply le_of_eq
  ring

end XY.Square.Near
