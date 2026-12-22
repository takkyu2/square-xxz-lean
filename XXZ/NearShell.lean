module

public import XXZ.NearMotion
public import XXZ.NearReach

/-!
# Splitting off the interactions touching a given pair
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso NormedSpace
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

theorem term_adj (t K μ h : ℝ) (i j : X) : (term t K μ h i j)ᴴ = term t K μ h i j := by
  have he : Commute (hop j j) (hop i i) := by
    by_cases hd : j=i
    · subst j; exact Commute.refl _
    exact ((ll hd true true).mul_right (ll hd true false)).mul_left
      ((ll hd false true).mul_right (ll hd false false))
  simp only [term,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,
    Complex.star_def,map_div₀,map_neg,map_ofNat,Complex.conj_ofReal,hop_adj,xh,he.eq,
    add_comm (hop j i)]

def generator (t K μ h E : ℝ) (L : ℕ) := Complex.I • gapOp t K μ h E L

def unitEdge (t K μ h : ℝ) (a : Edge L) :=
  Complex.I • term t K μ h a.1 (dst a)

def shell (t K μ h : ℝ) (i j : Site L) :=
  ∑ a ∈ touching i j, unitEdge t K μ h a

theorem gen_adj (t K μ h E : ℝ) (L : ℕ) :
    (generator t K μ h E L)ᴴ = -generator t K μ h E L := by
  rw [generator,conjTranspose_smul,Complex.star_def,Complex.conj_I,(gap_hermitian ..).eq,neg_smul]

theorem shell_adj (t K μ h : ℝ) (i j : Site L) :
    (shell t K μ h i j)ᴴ = -shell t K μ h i j := by
  simp only [shell,unitEdge,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_I,
    term_adj,neg_smul,sum_neg_distrib]

theorem outside_zero {i j : Site L} {A : Op (Site L)} (ha : Touched i j A) (a : Edge L)
    (hh : a ∉ touching i j) (t K μ h : ℝ) : adOp A (unitEdge t K μ h a) = 0 := by
  rw [touching,mem_union,not_or] at hh
  obtain ⟨hs,hd⟩ := outside a hh.1
  obtain ⟨hs',hd'⟩ := outside a hh.2
  have he := term_local t K μ h a.1 (dst a) A
    (fun b => (ha _ (ll hs.symm b) (ll hs'.symm b)).symm)
    (fun b => (ha _ (ll hd.symm b) (ll hd'.symm b)).symm)
  rw [unitEdge,ad_smul,adOp,he.eq,sub_self,smul_zero]

theorem outside_commute {i j : Site L} {A : Op (Site L)} (ha : Touched i j A) (t K μ h E : ℝ) :
    Commute A (generator t K μ h E L - shell t K μ h i j) := by
  have hg : generator t K μ h E L = (∑ a : Edge L, unitEdge t K μ h a) -
      Complex.I • (E:ℂ) • (1 : Op (Site L)) := by
    rw [generator,gapOp,split,smul_sub]
    simp only [unitEdge,dst,Finset.smul_sum,Fintype.sum_prod_type]
  change _ * _ = _ * _
  apply sub_eq_zero.mp
  change adOp A _ = 0
  rw [hg,ad_sub,ad_sub,ad_smul,ad_smul,show adOp A 1 = 0 by simp [adOp],smul_zero,
    smul_zero,sub_zero,shell,ad_sum,ad_sum,sub_eq_zero]
  exact (sum_subset (subset_univ _) (fun a _ hh => outside_zero ha a hh t K μ h)).symm

end XY.Square.Near
