module

public import XXZ.PoleSum
public import XXZ.PoleBox
public import XXZ.Diamagnetism

/-!
# Reflection positivity for every positive auxiliary frequency in the even torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B H : Op X}
  {L : ℕ} {t K u : ℝ} {ψ : Wave (Site L)}

theorem inverse_pos (h : H.IsHermitian) (hf : Good d H) {v : Wave X}
    (hp : (d.pack v).PosSemidef) (hz : H *ᵥ v = 0) (hu : u ≠ 0) (hw : Twins d A B) :
    0 ≤ (ev v (B * (inverse h u * A))).re := by
  obtain ⟨S,hl,hr⟩ := hw
  have hg : carry d H (d.pack v) = 0 := by rw [carry_apply,restore,hz]; rfl
  have hs (Y) : trace (carry d H Y * d.pack v) = 0 := by
    rw [carry_apply,← hp.isHermitian.eq,← d.pairing]
    change br v (H *ᵥ d.unpack Y) = 0
    rw [← h.eq,← br_adj,hz]
    simp [br]
  let Z := (inverse h u * A) *ᵥ v
  have he : carry d (offset H u) (d.pack Z) = S * d.pack v := by
    unfold Z
    rw [carry_apply,restore,mulVec_mulVec,← Matrix.mul_assoc,forward h hu,one_mul,
      hl,conjTranspose_one,mul_one]
  have ho (Y) : carry d (offset H u) Y = carry d H Y + (Complex.I*u) • Y := by
    rw [offset,carry_add,carry_smul,carry_one]
  have hx := CutForm.response hf hp hg hs _ ho (shift_inj d h hu) he
  rw [ev,← mulVec_mulVec,d.pairing,hr,one_mul]
  rwa [conjTranspose_mul,← Matrix.mul_assoc] at hx

theorem filter_pos (h : H.IsHermitian) (hf : Good d H) {v : Wave X}
    (hp : (d.pack v).PosSemidef) (hz : H *ᵥ v = 0) (hu : 0 < u) (hw : Twins d A B) :
    0 ≤ (ev v (B * (filterOp H u * A))).re := by
  have he := congrArg (fun M => ev v (B * (M * A))) (together h hu)
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,ev_add,ev_smul,
    two_mul] at he
  have hk := congrArg Complex.re he
  simp only [Complex.add_re] at hk
  linarith only [hk,inverse_pos h hf hp hz hu.ne' hw,
    inverse_pos h hf hp hz (neg_ne_zero.mpr hu.ne') hw]

theorem pole_rp (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : Ground t K (2*K) L ψ) (a : Bool) (x : Site L)
    (hp : ((line hl a x).pack ψ).PosSemidef) (hu : 0 < u)
    {A B} (hw : Twins (line hl a x) A B) :
    0 ≤ (ev ψ (B * (filterOp (Momentum.liftCost t K ψ) u * A))).re := by
  apply filter_pos (shifted_hermitian _ _ _ _ _) (shift hl ht hk a x _) hp _ hu hw
  rw [shifted,sub_mulVec,smul_mulVec,one_mulVec,hg.eigen,sub_self]

end XY.Square.Poles
