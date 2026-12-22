module

public import XXZ.RillTrial

/-!
# Commutator expansion against an arbitrary spatially truncated current
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Matrix Expansion Rill Jet
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}

def region (G : Finset (Site L)) (c : Weights) :=
  ∑ x ∈ G, ∑ i : Index, c i • Expansion.atSite x (Expansion.shape i)

theorem flow_eq (G : Finset (Site L)) (t : ℝ) : region G (Expansion.flux t false) = flow t G := by
  rw [region,flow,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,Expansion.flux,
    Expansion.shape,Expansion.atSite,bond,ladder_adj,hop,shiftMap,smul_sub]
  abel

def viewed (G : Finset (Site L)) (x : Site L) (u : Cell) : ℂ := flag G (x + project L u)

theorem at_anchor (G : Finset (Site L)) (x : Site L) (u a : Cell) :
    viewed G x (u-a) = if anchor x u a ∈ G then (1:ℂ) else 0 := by
  have hh : project L (u-a) = project L u - project L a := by
    apply eq_sub_iff_add_eq.mpr
    rw [← project_add,sub_add_cancel]
  simp only [viewed,flag,hh,← add_sub_assoc,anchor,shiftMap,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero]
  rfl

theorem anchored (G : Finset (Site L)) (x : Site L) (u : Cell) (b : Bool) (i : Index) :
    (∑ y ∈ G, adOp (Expansion.atSite y (Expansion.shape i)) (ladder (shiftMap L x u) b)) =
      ∑ a ∈ support i, viewed G x (u-a) •
        adOp (Expansion.atSite x (hit u i a)) (ladder (shiftMap L x u) b) := by
  have hi : Set.InjOn (anchor x u) (↑(support i)) := by
    intro a ha a' ha' he
    exact inj_support L i ha ha' (by simpa [anchor] using he)
  let F := fun y => adOp (Expansion.atSite y (Expansion.shape i)) (ladder (shiftMap L x u) b)
  have he : ∑ y ∈ G, F y = ∑ y ∈ (support i).image (anchor x u), if y ∈ G then F y else 0 := by
    rw [← sum_filter]
    apply (sum_subset (by intro y hy; exact (mem_filter.mp hy).2) ?_).symm
    intro y hy hy'
    exact ad_miss (fun hv => hy' (mem_filter.mpr ⟨hv,hy⟩)) b
  refine he.trans ?_
  rw [sum_image hi]
  simp only [F,hit_eq,at_anchor,ite_smul,one_smul,zero_smul]

theorem letter (G : Finset (Site L)) (x : Site L) (u : Cell) (b : Bool) (c : Weights) :
    adOp (region G c) (ladder (shiftMap L x u) b) =
      ∑ i, c i • ∑ a ∈ support i, viewed G x (u-a) •
        adOp (Expansion.atSite x (hit u i a)) (ladder (shiftMap L x u) b) := by
  rw [region,sum_comm,sum_ad]
  simp only [sum_ad,smul_ad,← Finset.smul_sum,anchored]

end XY.Square.Ripple
