module

public import XXZ.DecayCenter

/-!
# Power decay at a parameter-dependent distance scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Real

variable {X : Type} [Fintype X] {c p e : X → ℝ} {N a u z v d : ℝ}

def factor (v : ℝ) := exp (log (exp 1 + 20000*v)/18)

theorem index {r y B : ℝ} (hv : 1 ≤ v) (hb : y ≤ B)
    (h : ∀ L : ℕ, v*((L:ℝ)+3)^9 ≤ r → sqrt (L+3:ℝ) * y ≤ B) :
    ∃ N : ℝ, 1 ≤ N ∧ r ≤ (20000*v)*N^9 ∧ sqrt N * y ≤ B := by
  have hx : ∃ n : ℕ, r < v*((n:ℝ)+3)^9 := by
    obtain ⟨n,hn⟩ := exists_nat_gt r
    have hu : (n:ℝ)+3 ≤ (n+3:ℝ)^9 :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide)
    exact ⟨n,(show r < (n:ℝ)+3 by linarith).trans_le (hu.trans (le_mul_of_one_le_left
      (by positivity) hv))⟩
  let j := Nat.find hx
  have h₁ : r < v*((j:ℝ)+3)^9 := Nat.find_spec hx
  have h₂ (n) (hn : n < j) : v*((n:ℝ)+3)^9 ≤ r :=
    not_lt.mp (Nat.find_min hx hn)
  cases hj : j with
  | zero =>
    rw [hj] at h₁
    exact ⟨1,le_rfl,by norm_num at h₁ ⊢; linarith,by simpa⟩
  | succ n =>
    have hu := h₂ n (by omega)
    refine ⟨(n:ℝ)+3,by linarith [Nat.cast_nonneg (α := ℝ) n],?_,h n hu⟩
    rw [hj,Nat.cast_succ] at h₁
    apply h₁.le.trans
    rw [mul_comm 20000,mul_assoc]
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1+3)
      (show (n:ℝ)+1+3 ≤ 3*(n+3:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n]) 9
    rw [mul_pow] at hl
    apply mul_le_mul_of_nonneg_left (hl.trans ?_) (by linarith)
    gcongr
    norm_num

theorem envelope {r y B : ℝ} (hv : 1 ≤ v) (hr : 0 ≤ r) (hy : 0 ≤ y) (hb : y ≤ B)
    (h : ∀ L : ℕ, v*((L:ℝ)+3)^9 ≤ r → sqrt (L+3:ℝ) * y ≤ B) :
    y ≤ B * factor v * logEnvelope (1/18) r := by
  obtain ⟨N,hn,hu,hb'⟩ := index hv hb h
  have hp : 0 < N := by linarith
  have hp' : 0 < v := by linarith
  have he : exp 1 + r ≤ (exp 1 + 20000*v) * N^9 := by
    linarith only [hu,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=9) hn) (exp_pos 1).le]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  have hx : 1 ≤ log (exp 1 + r) :=
    (le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_right hr)
  have hh := rpow_le_rpow_of_exponent_le hx (by norm_num : (3:ℝ)/5 ≤ 1)
  rw [rpow_one] at hh
  have hd : 1 ≤ sqrt N * factor v * logEnvelope (1/18) r := by
    rw [factor,logEnvelope,← exp_log (by positivity : 0 < sqrt N),
      log_sqrt hp.le,← exp_add,← exp_add,one_le_exp_iff]
    norm_num at hl
    linarith only [hl,hh]
  have hv' := mul_le_mul_of_nonneg_right hb' (show 0 ≤ factor v by unfold factor; positivity)
  linarith only [mul_le_mul_of_nonneg_left hd hy,
    mul_le_mul_of_nonneg_right hv' (by unfold logEnvelope; positivity : 0 ≤ logEnvelope (1/18) r)]

end XY.Square.Near
