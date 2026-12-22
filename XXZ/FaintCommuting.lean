module

public import XXZ.FaintBloom

/-!
# A collective lowering or raising commutes asymptotically with a one-site flip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

theorem Bloom.next (h : Bloom l α) : Bloom l.next (raised l α) :=
  ⟨fun x => ⟨h.soft.pull (first F), (first F).eventually h.unit,
    (h.full x).reaches.comp (first F)⟩,(first F).eventually h.real⟩

theorem Small.tiny (h : Small l α) (ha : Tendsto (fun i => ‖A₁ i‖) F (𝓝 0)) :
    Tiny l (fun i => A₁ i *ᵥ α i) := by
  obtain ⟨D,_,hd⟩ := h.bound
  have he := (ha.pow 2).mul_const D
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => mass_nonneg _) ?_ he
  filter_upwards [hd] with i hi
  exact (Pulse.mass_bound ..).trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))

theorem Bloom.insert (h : Bloom l α) (ht : 0 < p.1) (x : Pts l) :
    Tiny l.next (fun i => (l.mean i)ᴴ *ᵥ (ladder (x i.2) false *ᵥ α i.2) -
      (half p:ℂ) • (ladder (x i.2) false *ᵥ α i.2)) := by
  let B : Ops l.next := fun i => ladder (x i.2) false
  have hc : Tendsto (fun i => ‖adOp (l.mean i)ᴴ (B i)‖) (rounds F) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (l.scope.ratio 2)
    filter_upwards [l.scope.inj] with i hi
    rw [Road.mean,Tower.wide_adj,wide,smul_ad,Tower.scale_norm]
    exact div_le_div_of_nonneg_right (ad_collective hi _ _ _) (volume_pos _).le
  have hu := h.next.soft.small.tiny hc
  have hv := (h.concentrate ht).2.map (A₁:=B) (D:=1) (Eventually.of_forall fun _ => ladder_op_norm ..)
  have hw := hu.add hv
  simp only [adOp,sub_mulVec,← mulVec_mulVec,mulVec_sub,mulVec_smul,B,raised,sub_add_sub_cancel] at hw
  exact hw

theorem Soft.mix (hu : Soft l α) (hv : Soft l β) (ht : 0 < p.1)
    (hw : ∀ᶠ i in F, mass (α i) = 1) (ha : ∀ᶠ i in F, Upper.Plain (α i))
    (hb : ∀ᶠ i in F, Upper.Plain (β i)) (x : Cell) :
    Tendsto (fun i : ℕ × ι =>
      (br (α i.2) (ladder (l.loc x i.2) true *ᵥ (l.mean i *ᵥ β i.2))).re -
      (br (β i.2) (ladder (l.loc x i.2) true *ᵥ (l.mean i *ᵥ α i.2))).re) (rounds F) (𝓝 0) := by
  apply Tendsto.curry (f:=fun (R : ℕ) i =>
    (br (α i) (ladder (l.loc x i) true *ᵥ (l.mean (R,i) *ᵥ β i))).re -
    (br (β i) (ladder (l.loc x i) true *ᵥ (l.mean (R,i) *ᵥ α i))).re)
  refine Eventually.of_forall fun R => ?_
  have he := (tendsto_finsetSum univ fun i _ => hu.wedge hv ht hw ha hb x (liftSite R i)).const_mul
    (volume R)⁻¹
  simp only [sum_const_zero,mul_zero,sum_sub_distrib,mul_sub,hop,← mulVec_mulVec] at he
  simp only [Road.mean,wide,collective,Function.comp_apply,smul_mulVec,Matrix.sum_mulVec,
    mulVec_smul,mulVec_sum,br_smul,br_sum,Complex.re_ofReal_mul,Complex.re_sum]
  exact he

end XY.Square.Faint
