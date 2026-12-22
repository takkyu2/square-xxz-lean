module

public import XXZ.ThreeMean
public import XXZ.TileLong

/-!
# An exact decomposition of the long current, also on overlapping windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Three

open Upper Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C P : Op X}
  {i j k : X} {a b c : Bool} {q r s t : ℝ}
  {T S U V : Finset X} {D : ℝ}

def Aligned (ψ : Wave X) (s : ℝ) : Prop := ∀ i, mean ψ (ladder i false) = s
def flow (i j : X) := hop i j - hop j i
def long (U V : Finset X) := box U fun i => box V fun j => flow i j

theorem Aligned.down (ha : Aligned ψ s) (i) :
    dev ψ i false = ladder i false - (s:ℂ) • 1 := by simp [dev,shift,signed,ha i]

theorem Aligned.up (ha : Aligned ψ s) (i) :
    dev ψ i true = (s:ℂ) • 1 - ladder i true := by
  have h₁ := congrArg Complex.re (ev_adjoint ψ (ladder i false))
  rw [ladder_adj,Bool.not_false,Complex.conj_re] at h₁
  have he : mean ψ (signed i true) = -s := by
    change (ev ψ (-ladder i true)).re = -s
    rw [← neg_one_smul ℂ (ladder i true),ev_smul,neg_one_mul,Complex.neg_re,h₁]
    exact congrArg Neg.neg (ha i)
  rw [dev,shift,he,Complex.ofReal_neg,neg_smul,sub_neg_eq_add]
  simp [signed,sub_eq_add_neg,add_comm]

theorem Aligned.current (ha : Aligned ψ s) (i j) :
    flow i j =
      (s:ℂ) • (skew j - skew i) -
      (dev ψ i true * dev ψ j false - dev ψ j true * dev ψ i false) := by
  rw [ha.up,ha.up,ha.down,ha.down,flow,hop,hop,skew_eq,skew_eq]
  simp only [mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,smul_sub]
  abel

theorem Aligned.windows (ha : Aligned ψ s) (hu : U.Nonempty) (hv : V.Nonempty) :
    long U V = (s:ℂ) • (mode V - mode U) -
      (fluct ψ U true * fluct ψ V false - fluct ψ V true * fluct ψ U false) := by
  unfold long
  simp only [ha.current,box_sub,box_smul,box_const hu,box_const hv]
  unfold mode fluct
  rw [box_mul]
  simp only [mul_box]
  simp only [box_mul]

theorem mode_adj (S : Finset X) : (mode S)ᴴ = -mode S := by
  simp only [mode,box,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_sum,skew_adj,sum_neg_distrib,smul_neg]

theorem mode_mass (hr : Plain ψ) (S : Finset X) :
    mass (mode S *ᵥ ψ) = avg S (fun i => avg S (fun j => link ψ i j)) := by
  have he (i j : X) : mean ψ ((skew i)ᴴ * skew j) = link ψ i j := by
    rw [link,skew_corr hr,one_mulVec,br_adj,mulVec_mulVec,br_ev,mean]
  have hv : (mode S)ᴴ = box S (fun i => (skew i)ᴴ) := by
    simp [mode,box,conjTranspose_smul,conjTranspose_sum]
  rw [← Complex.ofReal_re (mass _),← ev_square,hv,box_mul]
  change mean ψ _ = _
  simp only [mode,mean_box,mul_box,he]

theorem Rows.mass (h : Rows ψ q T S) (hr : Plain ψ) :
    XY.mass (mode S *ᵥ ψ) ≤ q^2 := by
  rw [mode_mass hr]
  apply avg_le h.nonempty
  intro i hi
  exact (div_le_iff₀' (by exact_mod_cast card_pos.mpr h.nonempty : (0:ℝ) < S.card)).mpr
    (h.row _ (h.sub hi))

end XY.Square.Three
