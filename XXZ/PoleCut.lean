module

public import XXZ.PolePositive
public import XXZ.RebateBond

/-!
# Transport of the dissipation criterion to the split Fock basis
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

def packMap (d : Cut X I) : Wave X →ₗ[ℂ] Op I where
  toFun := d.pack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype I] in
theorem restore (d : Cut X I) (v : Wave X) : d.unpack (d.pack v) = v := by
  funext σ
  exact congrArg v (d.bits.apply_symm_apply σ)

def carry (d : Cut X I) (H : Op X) : Op I →ₗ[ℂ] Op I where
  toFun Y := d.pack (H *ᵥ d.unpack Y)
  map_add' Y Z := by
    change d.pack (H *ᵥ (d.unpack Y + d.unpack Z)) = _
    rw [mulVec_add]
    rfl
  map_smul' a Y := by
    change d.pack (H *ᵥ (a • d.unpack Y)) = _
    rw [mulVec_smul]
    rfl

omit [Fintype I] in
theorem carry_apply (d : Cut X I) (H : Op X) (Y) : carry d H Y = d.pack (H *ᵥ d.unpack Y) := rfl

omit [Fintype I] in
theorem carry_add (d : Cut X I) (A B : Op X) (Y) :
    carry d (A+B) Y = carry d A Y + carry d B Y := by
  rw [carry_apply,add_mulVec]
  rfl

omit [Fintype I] in
theorem carry_smul (d : Cut X I) (A : Op X) (z : ℂ) (Y) :
    carry d (z • A) Y = z • carry d A Y := by
  rw [carry_apply,smul_mulVec]
  rfl

omit [Fintype I] in
theorem carry_one (d : Cut X I) (Y) : carry d 1 Y = Y := by
  rw [carry_apply,one_mulVec,Cut.pack_unpack]

theorem carry_act {a b} (h : d.Acting A a b) (Y) : carry d A Y = a * Y * bᴴ := by
  rw [carry_apply,h,Cut.pack_unpack]

def Good (d : Cut X I) (H : Op X) : Prop := CutForm (carry d H)

theorem Good.add (h : Good d A) (k : Good d B) : Good d (A+B) := by
  unfold Good
  convert CutForm.add h k using 1
  exact funext (carry_add d A B)

theorem Good.scale (h : Good d A) (hr : 0 ≤ t) : Good d ((t:ℂ) • A) := by
  unfold Good
  convert CutForm.scale h hr using 1
  exact funext (carry_smul d A _)

theorem Good.sum {κ : Type} (s : Finset κ) (f : κ → Op X) (h : ∀ k, Good d (f k)) :
    Good d (∑ k ∈ s, f k) := by
  unfold Good
  convert CutForm.sum s (fun k => carry d (f k)) h using 1
  funext Y
  simp only [carry_apply,sum_mulVec]
  exact map_sum (packMap d) _ _

theorem Good.scalar (d : Cut X I) (r : ℝ) : Good d ((r:ℂ) • 1) := by
  unfold Good
  convert CutForm.halves (((r:ℂ)/2) • (1 : Op I)) using 1
  funext Y
  rw [carry_smul,carry_one,conjTranspose_smul,Complex.star_def,map_div₀,Complex.conj_ofReal,
    map_ofNat,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,← add_smul,
    add_halves]

theorem Good.twins (h : Twins d A B) : Good d (A+B) := by
  obtain ⟨S,ha,hb⟩ := h
  unfold Good
  convert CutForm.halves S using 1
  funext Y
  rw [carry_add,carry_act ha,carry_act hb,conjTranspose_one,mul_one,one_mul]

theorem Good.cross (h : Twins d A B) : Good d (-(A * B)) := by
  obtain ⟨S,ha,hb⟩ := h
  unfold Good
  convert CutForm.join S using 1
  funext Y
  rw [← neg_one_smul ℂ,carry_smul,carry_act (ha.mul hb),mul_one,one_mul,neg_one_smul]

end XY.Square.Poles
