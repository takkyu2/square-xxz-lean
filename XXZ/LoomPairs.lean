module

public import XXZ.LoomPanels

/-!
# Indexed involutions for the two sets of directed moves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open Contraction
open SquareBand.Gram


def above (d : ℕ) (i : Fin n) := Nat.ble d i.val

def pairTest (d n : ℕ) (P : Words) (i : ℕ) :=
  Nat.ble n (P i) || (P (P i) == i && (Nat.ble d i != Nat.ble d (P i)))

structure Paired (n d : ℕ) (P : Words) : Prop where
  back : ∀ i j : Fin n, P i = j.val → P j = i.val
  cross : ∀ i j : Fin n, P i = j.val → above d i ≠ above d j

variable {P : Words}

theorem paired_test (ht : Test.each n (pairTest d n P)) : Paired n d P := by
  have hh (i j : Fin n) (he : P i = j.val) :
      P j = i.val ∧ above d i ≠ above d j := by
    have hl := Test.each_iff.mp ht i
    simpa only [pairTest,he,Nat.ble_eq,show ¬n ≤ j.val from not_le.mpr j.isLt,
      Bool.or_eq_true,false_or,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,above] using hl
  exact ⟨fun i j he => (hh i j he).1,fun i j he => (hh i j he).2⟩

def moves (h : Paired n d P) : Moves (Fin n) where
  edges := univ.filter fun z => above d z.1 = true ∧ P z.1 = z.2.val
  left := by
    intro i hi j hj he
    exact Prod.ext he (Fin.ext (by rw [← (mem_filter.mp hi).2.2,he,(mem_filter.mp hj).2.2]))
  right := by
    intro i hi j hj he
    have h₁ := h.back i.1 i.2 (mem_filter.mp hi).2.2
    have h₂ := h.back j.1 j.2 (mem_filter.mp hj).2.2
    exact Prod.ext (Fin.ext (by rw [← h₁,he,h₂])) he

theorem edge_iff (h : Paired n d P) (i j : Fin n) :
    (i,j) ∈ (moves h).edges ↔ above d i = true ∧ P i = j.val := by
  simp [moves]

theorem op_entry (h : Paired n d P) (i j : Fin n) :
    (moves h).op i j = if P i = j.val then (2:ℝ)⁻¹ else 0 := by
  let E := (moves h).edges
  have ha (i j : Fin n) :
      (∑ e ∈ E, (Matrix.single e.1 e.2 (1:ℝ)) i j) = if (i,j) ∈ E then 1 else 0 := by
    have he (e : Fin n × Fin n) : (Matrix.single e.1 e.2 (1:ℝ)) i j = if e = (i,j) then 1 else 0 := by
      simp only [Matrix.single_apply,Prod.ext_iff]
    simp only [he,sum_ite_eq']
  have hb (i j : Fin n) :
      (∑ e ∈ E, (Matrix.single e.2 e.1 (1:ℝ)) i j) = if (j,i) ∈ E then 1 else 0 := by
    simpa only [Matrix.single_apply,and_comm] using ha j i
  rw [Moves.op,Matrix.sum_apply]
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,← mul_sum,sum_add_distrib]
  rw [ha,hb]
  unfold E
  simp only [edge_iff,show P j = i.val ↔ P i = j.val from ⟨h.back j i,h.back i j⟩]
  by_cases hp : P i = j.val
  · have ht := h.cross i j hp
    cases hi : above d i <;> cases hj : above d j <;> simp [hp,hi,hj] at ht ⊢
  simp [hp]

end Board

end XY.Square.Weld.Loom
