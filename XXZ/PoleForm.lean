module

public import XXZ.DotsTwins

/-!
# A finite matrix criterion for reflection positivity at nonzero frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ} {F G : Matrix ι ι ℂ → Matrix ι ι ℂ}

/-- The support condition allows a singular ground matrix. -/
structure CutForm (F : Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop where
  reflect : ∀ X, F Xᴴ = (F X)ᴴ
  support : ∀ {P}, PosSemidef P → ∀ v, P *ᵥ v = 0 →
    star v ⬝ᵥ (F P) *ᵥ v ≤ 0 ∧ (star v ⬝ᵥ (F P) *ᵥ v = 0 →
      ∀ C, (F (C * P) - C * F P) *ᵥ v = 0)
  diffuse : ∀ {P}, PosSemidef P → ∀ C,
    ((F (C * P) - C * F P) * Cᴴ - (F (C * P * Cᴴ) - C * F (P * Cᴴ))).PosSemidef

theorem CutForm.add (hf : CutForm F) (hg : CutForm G) :
    CutForm (fun X => F X + G X) := by
  refine ⟨fun X => by rw [hf.reflect,hg.reflect,conjTranspose_add],?_,?_⟩
  · intro P hp v hv
    obtain ⟨he,hi⟩ := hf.support hp v hv
    obtain ⟨hk,hl⟩ := hg.support hp v hv
    rw [add_mulVec,dotProduct_add]
    refine ⟨add_nonpos he hk,fun h C => ?_⟩
    have h1 := hi (he.antisymm (h.ge.trans (add_le_of_nonpos_right hk))) C
    have h2 := hl (hk.antisymm (h.ge.trans (add_le_of_nonpos_left he))) C
    rw [Matrix.mul_add,add_sub_add_comm,add_mulVec,h1,h2,add_zero]
  · intro P hp C
    rw [Matrix.mul_add,Matrix.mul_add,add_sub_add_comm,add_sub_add_comm (F _),
      Matrix.add_mul,add_sub_add_comm]
    exact (hf.diffuse hp C).add (hg.diffuse hp C)

theorem CutForm.zero : CutForm (fun _ : Matrix ι ι ℂ => (0 : Matrix ι ι ℂ)) := by
  constructor
  · simp
  · intro P hp v hv
    simp
  · intro P hp C
    simpa using (PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)

theorem CutForm.scale (hf : CutForm F) {r : ℝ} (hr : 0 ≤ r) :
    CutForm (fun X => (r:ℂ) • F X) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simpa using (CutForm.zero (ι:=ι))
  have hz : 0 ≤ (r:ℂ) := Complex.nonneg_iff.mpr ⟨hr,rfl⟩
  refine ⟨fun X => by rw [hf.reflect,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal],?_,?_⟩
  · intro P hp v hv
    obtain ⟨he,hi⟩ := hf.support hp v hv
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hz he,fun hh C => ?_⟩
    rw [Matrix.mul_smul,← smul_sub,smul_mulVec,hi ((mul_eq_zero.mp hh).resolve_left
      (Complex.ofReal_ne_zero.mpr h.ne')) C,smul_zero]
  · intro P hp C
    rw [Matrix.mul_smul,Matrix.mul_smul,← smul_sub,← smul_sub,Matrix.smul_mul,← smul_sub]
    exact (hf.diffuse hp C).smul hz

theorem CutForm.sum {κ : Type} (s : Finset κ) (f : κ → Matrix ι ι ℂ → Matrix ι ι ℂ)
    (h : ∀ k, CutForm (f k)) : CutForm (fun X => ∑ k ∈ s, f k X) := by
  induction s using Finset.induction_on with
  | empty => simpa using (CutForm.zero (ι:=ι))
  | @insert k s hk ih => simpa only [Finset.sum_insert hk] using (h k).add ih

theorem CutForm.halves (A : Matrix ι ι ℂ) : CutForm (fun X => A * X + X * Aᴴ) := by
  refine ⟨fun X => by simp [add_comm],?_,?_⟩
  · intro P hp v hv
    have h : star v ᵥ* P = 0 := by rw [← hp.isHermitian.eq,← star_mulVec,hv,star_zero]
    simp only [add_mulVec,← mulVec_mulVec,hv,mulVec_zero,zero_add,dotProduct_mulVec (star v) P,
      h,zero_dotProduct,le_refl,true_and,Matrix.mul_add,Matrix.mul_assoc,add_sub_add_right_eq_sub]
    intro _ C
    simp [sub_mulVec,← mulVec_mulVec,hv]
  · intro P hp C
    simp only [Matrix.mul_add,Matrix.mul_assoc,add_sub_add_right_eq_sub,Matrix.sub_mul,
      sub_self,PosSemidef.zero]

theorem CutForm.join (A : Matrix ι ι ℂ) : CutForm (fun X => -(A * X * Aᴴ)) := by
  refine ⟨fun X => by simp [Matrix.mul_assoc],?_,?_⟩
  · intro P hp v _
    have he := hp.dotProduct_mulVec_nonneg (Aᴴ *ᵥ v)
    have hw : star v ⬝ᵥ (-(A * P * Aᴴ)) *ᵥ v = -(star (Aᴴ *ᵥ v) ⬝ᵥ P *ᵥ Aᴴ *ᵥ v) := by
      rw [neg_mulVec,dotProduct_neg,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
        star_mulVec,conjTranspose_conjTranspose]
    rw [hw]
    refine ⟨neg_nonpos.mpr he,fun h C => ?_⟩
    have hz := hp.dotProduct_mulVec_zero_iff.mp (neg_eq_zero.mp h)
    simp only [sub_mulVec,neg_mulVec,← mulVec_mulVec,hz,mulVec_zero,neg_zero,sub_self]
  · intro P hp C
    convert hp.mul_mul_conjTranspose_same (A*C-C*A) using 1
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul]
    noncomm_ring

end XY.Square.Poles
