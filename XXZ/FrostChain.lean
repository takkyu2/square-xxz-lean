module

public import XXZ.FacetDetect
public import XXZ.ResponseCenter

/-!
# Time-dependent products in the full tensor space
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

def serial : {m : ℕ} → (Fin m → Op X) → Op X
  | 0, _ => 1
  | m+1, F => F 0 * serial (fun i : Fin m => F i.succ)

theorem serial_norm (F : Fin n → Op X) :
    ‖serial F‖ ≤ ∏ i, ‖F i‖ := by
  induction n with
  | zero => simp [serial]
  | succ n ih =>
    rw [serial,Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

theorem serial_diag (F : Fin n → Op X) (x : Config X) :
    ‖serial F x x‖ ≤ ∏ i, ‖F i‖ := by
  let v : Wave X := Pi.single x 1
  have h : mass v = 1 := by
    rw [mass,sum_eq_single x]
    · simp [v]
    · intro y _ h
      simp [v,h]
    simp
  have he : ev v (serial F) = serial F x x := by
    rw [ev,sum_eq_single x]
    · simp [v,Matrix.mulVec_single]
    · intro y _ h
      simp [v,h]
    simp
  rw [← he]
  exact (Response.val_bound _ _).trans (by rw [h,mul_one]; exact serial_norm _)

def wire (F : Fin (n+1) → Op X) (i j : Config X) (w : Fin n → Config X) :=
  ∏ k : Fin (n+1), F k (Fin.cons (α := fun _ => Config X) i w k)
    (Fin.snoc (α := fun _ => Config X) w j k)

theorem serial_entry (F : Fin (n+1) → Op X) (i j : Config X) :
    serial F i j = ∑ w : Fin n → Config X, wire F i j w := by
  induction n generalizing i with
  | zero =>
    simp [wire,serial]
    exact congrArg (F 0 i) (Fin.snoc_last (α:=fun _ : Fin 1 => Config X) j default).symm
  | succ n ih =>
    rw [serial,Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Config X)).sum_comp,Fintype.sum_prod_type]
    simp only [ih,Finset.mul_sum,Fin.consEquiv_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
    rw [wire,wire,Fin.prod_univ_succ (n:=n+1)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    simp

theorem ring_sum [NeZero n] (F : Fin n → Op X) :
    ∑ w : Fin n → Config X, ∏ i, F i (w i) (w (i+1)) = ∑ x, serial F x x := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Config X)).sum_comp,Fintype.sum_prod_type]
    simp only [serial_entry,Fin.consEquiv_apply]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun w _ => prod_congr rfl fun i _ => ?_
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.coeSucc_eq_succ]

end XY.Square.Frost
