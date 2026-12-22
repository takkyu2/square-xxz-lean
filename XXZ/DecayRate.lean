module

public import XXZ.DecayModel

/-!
# Comparison of a cubic length threshold with a logarithmic rate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset



def factor : ℝ := Real.exp (Real.log (Real.exp 1 + 128) / 6)

theorem index {r y B : ℝ} (hb : y ≤ B)
    (h : ∀ L : ℕ, 2*((L:ℝ)+3)^3 + 1 ≤ r → Real.sqrt (L+3:ℝ) * y ≤ B) :
    ∃ N : ℝ, 1 ≤ N ∧ r ≤ 128*N^3 ∧ Real.sqrt N * y ≤ B := by
  have hx : ∃ n : ℕ, r < 2*((n:ℝ)+3)^3 + 1 := by
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n,?_⟩
    have hu : (n:ℝ)+3 ≤ (n+3:ℝ)^3 :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let j := Nat.find hx
  have h₁ : r < 2*((j:ℝ)+3)^3 + 1 := Nat.find_spec hx
  have h₂ (n) (hn : n < j) : 2*((n:ℝ)+3)^3 + 1 ≤ r :=
    not_lt.mp (Nat.find_min hx hn)
  cases hj : j with
  | zero =>
    rw [hj] at h₁
    exact ⟨1,le_rfl,by norm_num at h₁ ⊢; linarith,by simpa⟩
  | succ n =>
    have hu := h₂ n (by omega)
    refine ⟨(n:ℝ)+3,by linarith [Nat.cast_nonneg (α := ℝ) n],?_,h n hu⟩
    rw [hj,Nat.cast_succ] at h₁
    have hn : (1:ℝ) ≤ n+3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1+3)
      (show (n:ℝ)+1+3 ≤ 2*(n+3:ℝ) by linarith) 3
    linarith only [h₁,hl,one_le_pow₀ (n := 3) hn]

theorem envelope {r y B : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (hb : y ≤ B)
    (h : ∀ L : ℕ, 2*((L:ℝ)+3)^3 + 1 ≤ r → Real.sqrt (L+3:ℝ) * y ≤ B) :
    y ≤ B * factor * logEnvelope (1/6) r := by
  obtain ⟨N,hn,hu,hv⟩ := index hb h
  have hp : 0 < N := by linarith
  have he : Real.exp 1 + r ≤ (Real.exp 1 + 128) * N^3 := by
    linarith only [hu,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hn) (Real.exp_pos 1).le]
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  have hx : 1 ≤ Real.log (Real.exp 1 + r) := by
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_right hr)
  have hh := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3:ℝ)/5 ≤ 1)
  rw [Real.rpow_one] at hh
  have hd : 1 ≤ Real.sqrt N * factor * logEnvelope (1/6) r := by
    rw [factor,logEnvelope,← Real.exp_log (by positivity : 0 < Real.sqrt N),
      Real.log_sqrt hp.le,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    norm_num at hl
    linarith only [hl,hh]
  have hv' := mul_le_mul_of_nonneg_right hv (by unfold factor; positivity : 0 ≤ factor)
  linarith only [mul_le_mul_of_nonneg_left hd hy,
    mul_le_mul_of_nonneg_right hv' (by unfold logEnvelope; positivity : 0 ≤ logEnvelope (1/6) r)]

end XY.Square.Decay
