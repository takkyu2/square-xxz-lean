module

public import XXZ.GaugeSolve

/-!
# Separating the first-order hops from the exact vacuum subtraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

def liftRow (M : Mat ι) := ∑ F, M ∅ F • create F

def part (M : Mat ι) := M - liftRow M

theorem lift_eq (M : Mat ι) (F A : Index ι) :
    liftRow M F A = (M * create F) ∅ A := by
  simp only [liftRow,Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun G _ => ?_
  have he := congrArg (fun B : Mat ι => B ∅ A) (cr_comm F G).eq
  simp [cr_mul] at he
  rw [he]

theorem part_eq (M : Mat ι) (F A : Index ι) :
    part M F A = (create F * M - M * create F) ∅ A := by
  rw [part,Matrix.sub_apply,Matrix.sub_apply,lift_eq,cr_mul]
  simp

theorem part_sub (A C : Mat ι) : part (A-C) = part A - part C := by
  simp only [part,liftRow,Matrix.sub_apply,sub_smul,sum_sub_distrib]
  abel

theorem part_flip (D : ι → Index ι) (e : ι) :
    part (flip D e) = flip D e - create (D e) := by
  simp only [part,liftRow]
  congr 1
  simp [flip,ite_smul]
  congr 1
  ext i
  simp [mem_symmDiff]

def base (D : ι → Index ι) (e : ι) := part (flip D e)

def error (D : ι → Index ι) (v : Coeff ι) (e : ι) := part (move D v e - flip D e)

theorem base_far {e : ι} {F : Index ι} (hf : F ∉ near D e) (A : Index ι) :
    base D e F A = 0 := by
  have h : Disjoint F (reach D e) := by simpa [near] using hf
  rw [base,part_eq,(cr_fl D e h).eq,sub_self]
  rfl

theorem error_far {e : ι} {F : Index ι} (hf : F ∉ near D e) (A : Index ι) :
    error D v e F A = 0 := by
  have h : Disjoint F (reach D e) := by simpa [near] using hf
  rw [error,part_sub,Matrix.sub_apply,part_eq,zero_far _ _ _ _ h,Matrix.zero_apply,
    ← base,base_far hf,sub_zero]

theorem residual {h t : ℝ} (hs : Solution D h t v) :
    rest D h t v = -(t:ℂ) • ((∑ e, base D e) + ∑ e, error D v e) := by
  ext F G
  have he := congrArg (fun M : Mat ι => M ∅ G) (rest_comm D h t v F)
  have hx : (∑ e, base D e) + (∑ e, error D v e) = ∑ e, part (move D v e) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [base,error,part_sub,add_sub_cancel]
  rw [hx,Matrix.smul_apply,Matrix.sum_apply]
  simp_rw [part_eq]
  simp only [Matrix.sub_apply,cr_mul,Matrix.smul_apply,Matrix.sum_apply,empty_union,
    disjoint_empty_left,ite_true] at he ⊢
  simpa [Matrix.mul_apply,rest_zero hs.hh hs.eqn] using he

end XY.Square.Walls
