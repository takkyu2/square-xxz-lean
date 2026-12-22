module

public import XXZ.FrostClock
public import XXZ.Gaussian

/-!
# Spatial divergences as diagonal staggered fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

def force (ho : 2 ∣ L+3) (b : Edge L → ℝ) : Field (Site L) :=
  fun σ => ∑ e, b e * (reading ho e.1 σ - reading ho (tip e) σ)

theorem sign_tip (ho : 2 ∣ L+3) (e : Edge L) : Crown.sign ho (tip e) = -Crown.sign ho e.1 := by
  rw [Crown.sign,Crown.sign,shade_tip]
  exact (show ∀ a : ZMod 2, (if a+1=0 then (1:ℤ) else -1) =
    -(if a=0 then 1 else -1) by decide) _

theorem read_spin (ho : 2 ∣ L+3) (x : Site L) :
    diag (reading ho x) = ((2*(Crown.sign ho x:ℝ):ℝ):ℂ) • spinZ x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext σ
  rw [diag,mulVec_diagonal,spinZ,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,number_action]
  by_cases h : shade ho x = 0 <;> cases hs : σ x <;>
    simp [Crown.sign,h,reading,Facet.val,Crown.dye,hs] <;> ring

theorem force_eq (ho : 2 ∣ L+3) (b : Edge L → ℝ) :
    diag (force ho b) = ∑ e, ((b e:ℝ):ℂ) • (diag (reading ho e.1) -
      diag (reading ho (tip e))) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diag,force,Matrix.sum_apply]
  simp [diag,h,Matrix.sum_apply]

theorem force_value (ho : 2 ∣ L+3) (b : Edge L → ℝ) (v : Wave (Site L)) :
    (ev v (diag (force ho b))).re = ∑ e,
      b e * (2*Crown.sign ho e.1*(Mirror.qz v e.1 + Mirror.qz v (tip e))) := by
  rw [force_eq,ev_sum,Complex.re_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [read_spin,read_spin,ev_smul,ev_sub,ev_smul,ev_smul,Complex.re_ofReal_mul,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,sign_tip,Int.cast_neg,Mirror.qz,Mirror.qz]
  ring

end XY.Square.Frost
