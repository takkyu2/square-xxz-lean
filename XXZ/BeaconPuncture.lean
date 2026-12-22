module

public import XXZ.BeaconWidth

/-!
# Removing the origin from a transverse window costs one summand
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

open Three
variable {S : Finset X} {i : X}

omit [Fintype X] in
theorem count_mode (hs : S.Nonempty) :
    ((S.card:ℝ):ℂ) • Three.mode S = ∑ i ∈ S, Upper.skew i := by
  have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [Three.mode,Three.box,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]

theorem erase_le [DecidableEq X] (hi : i ∈ S) (hs : 2 ≤ S.card) (hv : mass v = 1) :
    len (Three.mode (S.erase i) *ᵥ v) ≤ 2*len (Three.mode S *ᵥ v) + 2/S.card := by
  have he : (S.erase i).card = S.card-1 := card_erase_of_mem hi
  have hu := card_pos.mp (show 0 < (S.erase i).card by omega)
  have hd : (S.card:ℝ) ≤ 2*(S.erase i).card := by exact_mod_cast (by omega : S.card ≤ 2*(S.erase i).card)
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hh : (↑((S.erase i).card:ℝ):ℂ) • Three.mode (S.erase i) =
      ((S.card:ℝ):ℂ) • Three.mode S - Upper.skew i := by
    rw [count_mode hu,count_mode ⟨i,hi⟩,eq_sub_iff_add_eq,sum_erase_add _ _ hi]
  have ht : ((S.erase i).card:ℝ)*len (Three.mode (S.erase i) *ᵥ v) ≤
      (S.card:ℝ)*len (Three.mode S *ᵥ v)+1 := by
    rw [← len_scale_op (by positivity),hh,sub_mulVec]
    exact (len_sub ..).trans_eq (by rw [len_scale_op hc.le,len_unit (v:=Upper.skew i *ᵥ v) (by rw [Upper.skew_mass,hv])])
  have hb := mul_le_mul_of_nonneg_right hd (len_nn (Three.mode (S.erase i) *ᵥ v))
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,mul_div_cancel₀ _ hc.ne']
  linarith only [hb,ht]

def cells (hl : R ≤ L) := univ.map (Pin.embed hl)

theorem zero_in (hl : R ≤ L) : (0 : Site L) ∈ cells hl := by
  refine mem_map.mpr ⟨0,mem_univ _,?_⟩
  change project L (liftSite R 0) = 0
  simp [liftSite,project]

theorem box_eq (hl : R ≤ L) (b : Bool) :
    Three.box (cells hl) (fun i => ladder i b) = wide L R b := by
  rw [Three.box,cells,card_map,card_univ,sum_map]
  rfl

theorem mode_eq (hl : R ≤ L) :
    Three.mode (cells hl) = wide L R false - wide L R true := by
  rw [Three.mode,← box_eq hl,← box_eq hl,← box_sub]
  exact congrArg (Three.box _) (funext Upper.skew_eq)

set_option maxHeartbeats 500000 in
theorem puncture (hd : Big k) (hl : Azimuth.size k ≤ g.L) (hs : skewWidth g k ≤ 12*rate k) :
    let S := (cells hl).erase 0
    S.Nonempty ∧ len (Three.mode S *ᵥ g.v) ≤ 26*rate k := by
  have h₁ := hd.high
  have h₂ := hd.many
  have h₃ := hd.larger
  have h₄ := hd.thin
  have he : ((cells hl).card:ℝ) = (2:ℝ)^(2*k^10) := by
    rw [cells,card_map,card_univ]; exact site_eq hd.two
  have hm : 2 ≤ (cells hl).card := by
    have h : (2:ℝ) ≤ (cells hl).card := by rw [he]; exact le_self_pow₀ (by norm_num) (by omega)
    exact_mod_cast h
  have ht := erase_le (zero_in hl) hm g.unit
  rw [mode_eq hl,he,div_eq_mul_inv] at ht
  have hy : down (2*k^10) ≤ rate k := down_mono (by omega)
  exact ⟨card_pos.mp (by rw [card_erase_of_mem (zero_in hl)]; omega),
    ht.trans (by unfold skewWidth at hs; unfold down at hy; linarith only [hs,hy])⟩

end XY.Square.Beacon
