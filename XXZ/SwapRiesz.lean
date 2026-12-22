module

public import XXZ.CurrentBounds
public import XXZ.FreeFlow
public import XXZ.OverlapPos

/-!
# Positive-source resolvent and the zero-row estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {X : Type} [Fintype X] {A : Op X} {u v : Wave X} {ψ : Wave (Site L)}

def res (ha : A.IsHermitian) (s : ℝ) :=
  resolve ha fun i => (((1+s*ha.eigenvalues i)⁻¹ : ℝ) : ℂ)

theorem symm (ha : A.IsHermitian) (s : ℝ) : (res ha s).IsHermitian :=
  resolve_real ha _

theorem resol (ha : A.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i) (hs : 0 ≤ s) :
    (1 + (s:ℂ) • A) * res ha s = 1 := by
  conv_lhs => lhs; rw [← resolve_eq ha, ← resolve_one ha, resolve_smul, resolve_add]
  rw [res,resolve_mul,← resolve_one ha]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,
    mul_inv_cancel₀ (show 1 + s * ha.eigenvalues i ≠ 0 by have := hn i; positivity)]

theorem resol_flip (ha : A.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i) (hs : 0 ≤ s) :
    res ha s * (1 + (s:ℂ) • A) = 1 := by
  simpa [Matrix.conjTranspose_mul,(symm ha s).eq,ha.eq] using
    congrArg Matrix.conjTranspose (resol ha hn hs)

theorem res_small (ha : A.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i) (hs : 0 ≤ s) :
    Upper.Small (res ha s) 1 := by
  intro v
  have he := congrArg Complex.re (ev_square v (res ha s))
  rw [(symm ha s).eq,res,resolve_mul,Complex.ofReal_re] at he
  simp only [← Complex.ofReal_mul,resolve_ev] at he
  rw [res,← he,one_pow,one_mul,mass_modes ha v]
  apply sum_le_sum
  intro i _
  have hh := hn i
  have hb : (1+s*ha.eigenvalues i)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [mul_nonneg hs hh])
  exact mul_le_of_le_one_right (sq_nonneg _) ((mul_le_of_le_one_right (by positivity) hb).trans hb)

theorem off (ht : 0 ≤ t) (hh : 0 ≤ h) {v : Wave (Site L)}
    {σ : Config (Site L)} (hz : v σ = 0) (hp : ∀ τ, 0 ≤ (v τ).re)
    (x : Site L) (b : Bool) :
    0 ≤ t * (swapWeight L σ v x b).re ∧
    t * (swapWeight L σ v x b).re ≤ -((gapOp t K μ h E L *ᵥ v) σ).re := by
  rw [gapOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
    hz,smul_zero,sub_zero,fieldOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,
    Upper.field_flip,hamiltonian_add,Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,
    diagonal_zero hz,smul_zero,add_zero,hamiltonian_action,hz]
  have hn (z : Site L) (a : Bool) : 0 ≤ (swapWeight L σ v z a).re := by
    unfold swapWeight
    dsimp only
    split
    · simp
    exact hp _
  simp only [ite_self,mul_zero,sub_zero,smul_eq_mul,neg_mul,Complex.neg_re,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.re_sum]
  rw [Finset.sum_neg_distrib,← Finset.mul_sum]
  refine ⟨mul_nonneg ht (hn x b),?_⟩
  have hl := single_le_sum (s:=univ) (fun a _ => hn x a) (mem_univ b)
  have hu := single_le_sum (s:=univ) (fun z _ => sum_nonneg (s:=univ)
    (fun a _ => hn z a)) (mem_univ x)
  linarith only [mul_le_mul_of_nonneg_left (hl.trans hu) ht,mul_nonneg hh
    (sum_nonneg (s:=univ) fun i _ => hp (toggle i σ))]

theorem res_upper (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (hs : 0 ≤ s) {u : Wave (Site L)} (hu : ∀ σ, (u σ).re ≤ ‖ψ σ‖)
    (τ : Config (Site L)) :
    ((res (gap_hermitian t K μ h E L) s *ᵥ u) τ).re ≤ ‖ψ τ‖ := by
  let w := res (gap_hermitian t K μ h E L) s *ᵥ u
  have hp (i : Config (Site L)) : 0 < ‖ψ i‖ := norm_pos_iff.mpr (Upper.everywhere ht hh hg i)
  obtain ⟨σ,_,hσ⟩ := exists_max_image univ (fun i => (w i).re / ‖ψ i‖) ⟨τ,mem_univ τ⟩
  let a := w σ / (‖ψ σ‖ : ℂ)
  let z := a • modulus ψ - w
  have hz : z σ = 0 := by
    simp only [z,a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,modulus]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp σ).ne'),sub_self]
  have hz' (i) : 0 ≤ (z i).re := by
    simp only [z,a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,modulus,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.div_ofReal_re,sub_nonneg]
    exact (div_le_iff₀ (hp i)).mp (hσ i (mem_univ _))
  have hx := off (K:=K) (μ:=μ) (E:=E) ht hh.le hz hz' (0:Site L) false
  have hj := hx.1.trans hx.2
  rw [show z = _ from rfl,Matrix.mulVec_sub,Matrix.mulVec_smul,
    (hg.modulus ht hh.le).zero,smul_zero,zero_sub,Pi.neg_apply,Complex.neg_re,neg_neg] at hj
  have he : w + (s:ℂ) • (gapOp t K μ h E L *ᵥ w) = u := by
    have hv := congrArg (· *ᵥ u) (resol (gap_hermitian t K μ h E L) hg.nonneg hs)
    rwa [← mulVec_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,one_mulVec,one_mulVec] at hv
  have hi := hu σ
  rw [← he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul] at hi
  have hk := (le_add_of_nonneg_right (mul_nonneg hs hj)).trans hi
  exact (div_le_one (hp τ)).mp ((hσ τ (mem_univ τ)).trans ((div_le_one (hp σ)).mpr hk))

theorem res_bound (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (hs : 0 ≤ s) {u : Wave (Site L)} (hu : ∀ σ, |(u σ).re| ≤ ‖ψ σ‖)
    (τ : Config (Site L)) :
    |((res (gap_hermitian t K μ h E L) s *ᵥ u) τ).re| ≤ ‖ψ τ‖ := by
  refine abs_le'.mpr ⟨res_upper ht hh hg hs (fun i => (le_abs_self _).trans (hu i)) τ,?_⟩
  have he := res_upper ht hh hg hs (u:=-u) (fun i => by
    rw [Pi.neg_apply,Complex.neg_re]
    exact (neg_le_abs _).trans (hu i)) τ
  rwa [Matrix.mulVec_neg,Pi.neg_apply,Complex.neg_re] at he

end XY.Square.SwapTail
