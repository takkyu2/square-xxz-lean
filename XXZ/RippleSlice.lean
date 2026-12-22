module

public import XXZ.RippleAnchor

/-!
# A weighted first commutator layer and ordinary subsequent layers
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

def subunit (c : Weights) (r : Cell → ℂ) (f : State) (z : Cell × Bool) :=
  ∑ i, c i * ∑ a ∈ Expansion.support i, r (z.1-a) * (f (Expansion.hit z.1 i a ++ [z]) - f (z :: Expansion.hit z.1 i a))

def slice (c : Weights) (r : Cell → ℂ) (f : State) : State
  | [] => 0
  | z::w => subunit c r (fun v => f (v++w)) z + slice c r (fun v => f (z::v)) w

theorem slice_one (c : Weights) (f : State) : slice c 1 f = Expansion.layer c f := by
  funext w
  induction w generalizing f with
  | nil => rfl
  | cons z w ih =>
    simp only [slice,Expansion.layer,subunit,Expansion.single,Pi.one_apply,one_mul,ih]

theorem subunit_eq (G : Finset (Site L)) (x : Site L) (c : Weights)
    (F : Dual L) (z : Cell × Bool) :
    subunit c (viewed G x) (Expansion.readAt x F) z = F (adOp (region G c) (ladder (shiftMap L x z.1) z.2)) := by
  rw [letter]
  simp only [subunit,Expansion.readAt,Expansion.append,Expansion.cons,show Expansion.atSite x [] = 1 from rfl,mul_one,map_sum,map_smul,
    smul_eq_mul,adOp,map_sub]

theorem slice_eq (G : Finset (Site L)) (x : Site L) (c : Weights) (F : Dual L) :
    slice c (viewed G x) (Expansion.readAt x F) = Expansion.readAt x (Expansion.pull F (region G c)) := by
  funext w
  change slice c (viewed G x) (Expansion.readAt x F) w = F (adOp (region G c) (Expansion.atSite x w))
  induction w generalizing F with
  | nil => simp [slice,Expansion.atSite,adOp]
  | cons z w ih =>
    have h₁ : (fun v => Expansion.readAt x F (v++w)) = Expansion.readAt x (Expansion.right F (Expansion.atSite x w)) := by
      funext v
      rw [Expansion.readAt,Expansion.append]
      rfl
    have h₂ : (fun v => Expansion.readAt x F (z::v)) =
        Expansion.readAt x (Expansion.left F (ladder (shiftMap L x z.1) z.2)) := rfl
    rw [slice,h₁,h₂,subunit_eq,ih,Expansion.cons,ad_product,map_add]
    rfl


def entry (c d : Weights) (n : ℕ) (f : State) (r : Cell → ℂ) :=
  ∑ i, d i * (Expansion.layer c)^[n] (slice d r f) (Expansion.shape i)

theorem entry_eq (hi : UniformWave ψ) (G : Finset (Site L)) (c d : Weights) (n : ℕ) :
    ev ψ (adOp (region G d) ((adOp (Expansion.total c L))^[n] (region G d))) =
      ∑ x ∈ G, entry c d n (inBox L ψ) (viewed G x) := by
  let F := (Expansion.pull (Expansion.value ψ) (region G d)).comp (Expansion.nested (Expansion.total c L) n)
  have he (x : Site L) (i : Index) :
      F (Expansion.atSite x (Expansion.shape i)) =
        (Expansion.layer c)^[n] (slice d (viewed G x) (inBox L ψ)) (Expansion.shape i) := by
    rw [← read_value hi x,slice_eq,layer_iter]
    simp only [F,LinearMap.comp_apply,nested_apply]
  have hm : ev ψ (adOp (region G d) ((adOp (Expansion.total c L))^[n] (region G d))) = F (region G d) := by
    simp only [F,LinearMap.comp_apply,nested_apply]
    rfl
  rw [hm]
  simp only [region,map_sum,map_smul,smul_eq_mul,he,entry]

end XY.Square.Ripple
