module

public import XXZ.Sheet.Bath.Certified

/-!
# Single-coordinate insertions on an open row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


variable [DecidableEq I]

theorem move_insert (e : X ≃ I × Y) (M : Mat I) :
    move e (insert e M) = onLeft I Y M := by
  ext x y
  change (onLeft I Y M) (e (e.symm x)) (e (e.symm y)) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def atOne (i : I) : Mat X →ₐ[ℝ] Mat (I → X) :=
  insert (Equiv.piSplitAt i (fun _ => X))

theorem atOne_op (i : I) (M : Mat X) :
    atOne i M = (View.point X i).op M := by
  let e := Equiv.piSplitAt i (fun _ => X)
  have hi := move_insert e M
  rw [onLeft_eq,← View.first_op] at hi
  apply (move e).injective
  rw [atOne,hi]
  symm
  apply move_view _ (fun _ => rfl)
  intro x y
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h _ j.2⟩

theorem atOne_other {i j : I} (h : j ≠ i) (M : Mat X) :
    move (Equiv.piSplitAt i (fun _ => X)) (atOne j M) =
    onRight X ({j // j ≠ i} → X) (atOne (⟨j,h⟩ : {j // j ≠ i}) M) := by
  rw [atOne_op,atOne_op,onRight_eq,← View.last_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  change (x i = y i ∧ (∀ k : {k // k ≠ i}, k ≠ ⟨j,h⟩ → x k = y k)) ↔
    ∀ k, k ≠ j → x k = y k
  constructor
  · rintro ⟨hi,hk⟩ k he
    by_cases hki : k = i
    · exact hki.symm ▸ hi
    exact hk ⟨k,hki⟩ (fun e => he (congrArg Subtype.val e))
  · intro hk
    exact ⟨hk i h.symm,fun k he => hk k (fun e => he (Subtype.ext e))⟩

theorem atOne_comm {i j : I} (h : i ≠ j) (M N : Mat X) :
    atOne i M * atOne j N = atOne j N * atOne i M := by
  let e := Equiv.piSplitAt i (fun _ => X)
  have hi : move e (atOne i M) = onLeft X ({j // j ≠ i} → X) M := by
    exact move_insert e M
  apply (move e).injective
  rw [map_mul,map_mul,hi,show move e (atOne j N) = _ from atOne_other h.symm N,
    tensor_lr,tensor_rl]

theorem atOne_bound {M : Mat X} {c : ℝ} (h : NormBound M c) (i : I) :
    NormBound (atOne i M) c := by
  rw [norm_gram]
  refine ⟨h.1,?_⟩
  let e := Equiv.piSplitAt i (fun _ => X)
  have hi : move e (atOne i M) = onLeft X ({j // j ≠ i} → X) M := by
    exact move_insert e M
  rw [← move_rayleigh e,map_neg,map_mul,show move e (atOne i M)ᴴ = (move e (atOne i M))ᴴ by rfl,
    hi,onLeft_eq]
  exact ((norm_gram ..).mp (h.left _)).2

end SquareBand.Film
