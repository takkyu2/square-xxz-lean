module

public import XXZ.SwapMoment
public import XXZ.SwapGrid

/-!
# A uniform extrapolation bound from resolvent moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {X : Type} [Fintype X] {A : Op X} {u v : Wave X} {ψ : Wave (Site L)}

def meshD (D : ℝ) (n : ℕ) := (4*D*((n:ℝ)+1)^3)⁻¹

theorem meshD_pos (hd : 0 < D) (n : ℕ) : 0 < meshD D n := by unfold meshD; positivity

theorem remainder (hd : 0 < D) (hs : 0 ≤ s) (hs' : s ≤ meshD D n*n^2) :
    s^n * Jet.grow D (n+1) ≤ D*((n:ℝ)+1)/4^n := by
  have hm : s * (D*((n:ℝ)+1)) ≤ (4:ℝ)⁻¹ := by
    apply (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ D*((n:ℝ)+1))).trans
    unfold meshD
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hf : ((n+1).factorial:ℝ) ≤ ((n:ℝ)+1)^(n+1) := by
    exact_mod_cast Nat.factorial_le_pow (n+1)
  rw [Jet.grow]
  calc
    _ ≤ s^n * (D*((n:ℝ)+1))^(n+1) := by
      rw [mul_pow D]
      gcongr
    _ = (s * (D*((n:ℝ)+1)))^n * (D*((n:ℝ)+1)) := by rw [pow_succ,mul_pow s,mul_assoc]
    _ ≤ ((4:ℝ)⁻¹)^n * (D*((n:ℝ)+1)) := by gcongr
    _ = _ := by rw [inv_pow,mul_comm,div_eq_mul_inv]

theorem jet_res (p g : ℕ → ℝ) (hs : ∀ k, p k = g k + s * g (k+1)) (n : ℕ) :
    jet p n s = g 0 - (-s)^n * g n := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [jet,sum_range_succ,← jet,ih,hs,pow_succ]
    ring

theorem extract (p : ℕ → ℝ) (hd : 0 < D) (hn : 0 < n) (hc : 0 ≤ c)
    (hp : ∀ s, 0 < s → ∃ g : ℕ → ℝ, (∀ k, p k = g k + s * g (k+1)) ∧
      s*|g 0| ≤ 2*c ∧ |g n| ≤ Jet.grow D (n+1)) :
    |p 0| ≤ (2*n+1:ℝ)*(2*c/meshD D n + D*((n:ℝ)+1)/4^n) := by
  have hd' := meshD_pos hd n
  apply extrapolate p hn hd' (by positivity)
  intro s hs hs'
  have hs0 := hd'.trans_le hs
  obtain ⟨g,hg,hg0,hgn⟩ := hp s hs0
  rw [jet_res p g hg]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_pow,abs_neg,abs_of_pos hs0]
  exact add_le_add ((le_div_iff₀' hd').mpr ((mul_le_mul_of_nonneg_right hs
    (abs_nonneg _)).trans hg0)) ((mul_le_mul_of_nonneg_left hgn (by positivity)).trans
      (remainder hd hs0.le hs'))

theorem recurrence (ha : A.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i) (hs : 0 ≤ s)
    (v u : Wave X) :
    (br v u).re = (br v (res ha s *ᵥ u)).re + s*(br v (res ha s *ᵥ (A *ᵥ u))).re := by
  have he := congrArg (fun Q => (br v (Q *ᵥ u)).re) (resol_flip ha hn hs)
  simp only [← mulVec_mulVec,add_mulVec,one_mulVec,smul_mulVec,Matrix.mulVec_add,
    Matrix.mulVec_smul,br_add,br_smul,Complex.add_re,Complex.re_ofReal_mul] at he
  exact he.symm

def pair (v : Config X → ℝ) : Wave X := fun σ => v σ

theorem pair_le {v : Config X → ℝ} (hv : ∀ σ, 0 ≤ v σ) (ψ : Wave X)
    (hu : ∀ σ, |(u σ).re| ≤ ‖ψ σ‖) :
    |(br (pair v) u).re| ≤ ∑ σ, v σ * ‖ψ σ‖ := by
  simp only [br,pair,Complex.conj_ofReal,Complex.re_sum,Complex.re_ofReal_mul]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (hv i)]
    exact mul_le_mul_of_nonneg_left (hu i) (hv i)

theorem mix (ht : 0 ≤ t) (hh : 0 < h) (hh' : h ≤ 1) (hg : FieldGround t K μ h E L ψ)
    {v : Config (Site L) → ℝ} (hv : ∀ σ, 0 ≤ v σ) (hm : mass (pair v) ≤ 1)
    (x : Site L) (b : Bool) (hn : 0 < n) :
    |(br (pair v) (gapOp t K μ h E L *ᵥ (pin x b *ᵥ modulus ψ))).re| ≤
      (2*n+1:ℝ)*(2*(∑ σ, v σ * ‖ψ σ‖)/meshD (32*B t K μ) n +
        32*B t K μ*((n:ℝ)+1)/4^n) := by
  let H := gapOp t K μ h E L
  let U := pin x b *ᵥ modulus ψ
  let p (k : ℕ) := (br (pair v) (H^(k+1) *ᵥ U)).re
  change |(br (pair v) (H *ᵥ U)).re| ≤ _
  rw [show (br (pair v) (H *ᵥ U)).re = p 0 by simp [p]]
  refine extract p (mul_pos (by norm_num) (B_pos ..)) hn (sum_nonneg fun i _ =>
    mul_nonneg (hv i) (norm_nonneg _)) ?_
  intro s hs
  let R := res (gap_hermitian t K μ h E L) s
  refine ⟨fun k => (br (pair v) (R *ᵥ (H^(k+1) *ᵥ U))).re,?_,?_,
    res_moment (hg.modulus ht hh.le) ⟨hh.le,hh'⟩ hs.le hm x b (n+1)⟩
  · intro k
    dsimp only
    rw [pow_succ' H (k+1),← mulVec_mulVec]
    exact recurrence _ hg.nonneg hs.le _ _
  have hu (i) : |(U i).re| ≤ ‖ψ i‖ := by
    dsimp only [U]
    rw [pin_apply]
    split <;> simp [modulus]
  have he := recurrence (gap_hermitian t K μ h E L) hg.nonneg hs.le (pair v) U
  dsimp only
  rw [pow_one,← abs_of_pos hs,← abs_mul,eq_sub_of_add_eq' he.symm]
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (pair_le hv ψ hu)
    (pair_le hv ψ (res_bound ht hh hg hs.le hu)))

end XY.Square.SwapTail
