module

public import XXZ.ColorLibrary

/-!
# The excitation form on arbitrary operators in the full box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

def pulse (w : World) (A B : Op (Site w.L)) : ℝ :=
  (ev w.ψ (Aᴴ * gen w (ratio w) B)).re

theorem pulse_eq (w : World) (A B : Op (Site w.L)) :
    pulse w A B =
      w.t⁻¹ * (br (A *ᵥ w.ψ) (Momentum.liftCost w.t w.K w.ψ *ᵥ (B *ᵥ w.ψ))).re := by
  rw [pulse,gen,actual,Matrix.mul_smul,ev_smul,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    ← br_ev,← mulVec_mulVec,← br_adj,adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    show _ = _ from w.hg.eigen,mulVec_smul,Momentum.liftCost,shifted,sub_mulVec,smul_mulVec,one_mulVec]

theorem pulse_pos (w : World) (A : Op (Site w.L)) : 0 ≤ pulse w A A := by
  rw [pulse_eq,br_ev]
  exact mul_nonneg (inv_nonneg.mpr w.ht.le) (w.hg.lower _)

theorem pulse_sym (w : World) (A B : Op (Site w.L)) : pulse w A B = pulse w B A := by
  let T := Momentum.liftCost w.t w.K w.ψ
  have h : Tᴴ = T := w.hg.positive.isHermitian
  rw [pulse_eq,pulse_eq,br_re_flip,br_adj T,h]

theorem gen_sum {α : Type} (w : World) (l : List (α × ℤ)) (F : α → Op (Site w.L)) :
    gen w d (lin l F) = lin l (fun i => gen w d (F i)) := by
  induction l with
  | nil => simp [gen,adOp,lin]
  | cons a l ih =>
    simp only [lin,total_cons] at ih ⊢
    rw [← ih,gen,gen,gen,adOp,adOp,adOp,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,add_sub_add_comm,smul_add,smul_sub,smul_comm (a.2:ℂ),smul_sub]
    simp only [smul_sub]

theorem pulse_bil {α : Type} (w : World) (l : List (α × ℤ)) (F : α → Op (Site w.L)) :
    0 ≤ bil l l (fun a b => pulse w (F a) (F b)) := by
  have hh := pulse_pos w (lin l F)
  rw [pulse,gen_sum,lin_adj,expand] at hh
  exact hh

theorem move_gen {e : Equiv.Perm (Site w.L)} {A B : Op (Site w.L)} (h : Network.Sym e)
    (ha : MovesOp e A B) : MovesOp e (gen w d A) (gen w d B) :=
  .smul _ (((h _ _ _).mul ha).sub (ha.mul (h _ _ _)))

theorem move_pulse {e : Equiv.Perm (Site w.L)} {A B F G : Op (Site w.L)}
    (h : Network.Sym e) (hw : move e w.ψ = w.ψ) (ha : MovesOp e A B) (hf : MovesOp e F G) :
    pulse w A F = pulse w B G := by
  have he (u v) : br (move e u) (move e v) = br u v :=
    Equiv.sum_comp (actConfig e) (fun σ => conj (u σ)*(v σ))
  have hh := he (A *ᵥ w.ψ) (gen w (ratio w) F *ᵥ w.ψ)
  rw [← ha,← move_gen (d:=ratio w) h hf,hw,br_adj,br_adj,mulVec_mulVec,mulVec_mulVec,
    br_ev,br_ev] at hh
  exact congrArg Complex.re hh.symm

end XY.Square.Dots.SpinForm
