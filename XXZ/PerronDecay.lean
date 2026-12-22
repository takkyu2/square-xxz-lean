module

public import XXZ.PerronMinor

/-!
# Convergence of normalized powers to the positive eigenprojection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Perron

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] {A B C D P Q : Matrix I I ℝ} {v w l r u : I → ℝ}
  {a b c d e h s t ε δ x y : ℝ} {i j : I} {m n : ℕ}

variable [DecidableEq I]

theorem Rays.decay (h : Rays A x l r) (ha : NN A) (hx : 0 ≤ x) (hu : x < 1) (i j : I) :
    Tendsto (fun n : ℕ => (A^n) i j) atTop (𝓝 0) := by
  have h₀ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hx hu).mul_const (r i)).div_const (r j)
  rw [zero_mul,zero_div] at h₀
  refine squeeze_zero (fun n => power_nn ha n _ _) (fun n => ?_) h₀
  rw [le_div_iff₀ (h.right j)]
  have hh : (A^n) i j * r j ≤ (A^n *ᵥ r) i :=
    single_le_sum (f:=fun k => (A^n) i k*r k)
      (fun k _ => mul_nonneg (power_nn ha n _ _) (h.right k).le) (mem_univ j)
  rw [h.col_pow] at hh
  exact hh

theorem Rays.powers (h : Rays A 1 l r) (ha : Positive A) :
    Tendsto (fun n : ℕ => A^n) atTop (𝓝 (vecMulVec r l)) := by
  obtain ⟨δ,hd,hl,hp⟩ := minor ha (vecMulVec r l)
  have hh := (h.peel δ).decay hp (sub_nonneg.mpr hl.le) (sub_lt_self _ hd)
  have he : Tendsto (fun n : ℕ => (A-δ • vecMulVec r l)^n) atTop (𝓝 0) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hh i)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hl.le)
    (sub_lt_self (1:ℝ) hd)).const_sub 1).smul_const (vecMulVec r l)
  have hf := he.add ht
  rw [sub_zero,one_smul,zero_add] at hf
  exact hf.congr (fun n => by rw [h.remain,sub_add_cancel])

theorem Rays.normalize (h : Rays A x l r) (ha : Positive A) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (x^n)⁻¹ • A^n) atTop (𝓝 (vecMulVec r l)) := by
  have hi := h.scale x⁻¹
  rw [inv_mul_cancel₀ hx.ne'] at hi
  simpa only [smul_pow,inv_pow] using hi.powers (fun i j => mul_pos (inv_pos.mpr hx) (ha i j))

theorem Rays.commute (h : Rays A x l r) (ha : Positive A) (hx : 0 < x)
    (hb : Commute B A) : Commute B (vecMulVec r l) := by
  have ht := h.normalize ha hx
  exact tendsto_nhds_unique (ht.const_mul B)
    ((ht.mul_const B).congr fun n => by rw [Matrix.smul_mul,Matrix.mul_smul,(hb.pow_right n).eq])

end XY.Square.Perron
