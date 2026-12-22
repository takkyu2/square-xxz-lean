module

public import XXZ.HeightTop

/-!
# Comparing a double transfer with the largest balanced single transfer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {x y i j : Y} {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}

theorem link_start {v : Bool} (hv : 0 ≤ u) (hp : ∀ τ, 0 < (u τ).re) (hx : σ x = v)
    (hα : 0 < α) (hβ : 0 ≤ β) (y : Y) (w : Bool) :
    0 < (((link x v α+link y w β) *ᵥ u) σ).re := by
  rw [add_mulVec,Pi.add_apply,Complex.add_re]
  apply add_pos_of_pos_of_nonneg _ (Complex.nonneg_iff.mp (link_pos y w hβ _ hv σ)).1
  rw [link,smul_mulVec,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,ladder_apply,ite_eq_left hx]
  exact mul_pos hα (hp _)

theorem link_two (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (h : α*γ*‖(hop x i *ᵥ u) σ‖ ≤ 1) :
    ‖((link x true α * link i false γ) *ᵥ u) σ‖ ≤ 1 := by
  rw [link,link,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_mulVec,Pi.smul_apply,smul_eq_mul,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hα,abs_of_nonneg hγ]
  exact h

def both (x y i j : Y) :=
  ladder x true * ladder y true * (ladder i false * ladder j false)

theorem bound (hu : Upper.Law u) (hv : 0 ≤ u) (hp : ∀ τ, 0 < (u τ).re)
    (hx : σ x = true) (hi : σ i = false)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₁ : α*γ*‖(hop x i *ᵥ u) σ‖ ≤ 1) (h₂ : α*δ*‖(hop x j *ᵥ u) σ‖ ≤ 1)
    (h₃ : β*γ*‖(hop y i *ᵥ u) σ‖ ≤ 1) (h₄ : β*δ*‖(hop y j *ᵥ u) σ‖ ≤ 1) :
    (α*β*(γ*δ)*‖(both x y i j *ᵥ u) σ‖)*‖u σ‖ ≤ 4 := by
  have ha := link_start hv hp hi hγ hδ.le j false
  have hb := link_start hv hp hx hα hβ.le y true
  obtain ⟨F,hF⟩ := four x y i j hα.le hβ.le hγ.le hδ.le ha.le hb.le
  have pos (x y : Y) (d : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      0 ≤ (link x d a+link y d b) *ᵥ u ∧ 0 ≤ (link x d a * link y d b) *ᵥ u := by
    rw [add_mulVec,← mulVec_mulVec]
    exact ⟨add_nonneg (link_pos x d ha.le _ hv) (link_pos y d hb.le _ hv),
      link_pos x d ha.le _ (link_pos y d hb.le _ hv)⟩
  obtain ⟨hU,hW⟩ := pos x y true hα hβ
  obtain ⟨hV,hT⟩ := pos i j false hγ hδ
  have he : ‖(((link x true α+link y true β)*(link i false γ+link j false δ)) *ᵥ u) σ‖ ≤ 4 := by
    rw [add_mul,mul_add,mul_add,add_mulVec,add_mulVec,add_mulVec,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    have h := (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (link_two hα.le hγ.le h₁) (link_two hα.le hδ.le h₂)))
      ((norm_add_le ..).trans (add_le_add (link_two hβ.le hγ.le h₃) (link_two hβ.le hδ.le h₄))))
    norm_num at h
    exact h
  have h := high hu hv (hp σ) hU hV hW hT rfl rfl ha hb hF he
  simp only [link,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_mulVec,Pi.smul_apply,
    smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα,abs_of_pos hβ,
    abs_of_pos hγ,abs_of_pos hδ] at h
  unfold both
  convert h using 1
  ring

end XY.Square.Height
