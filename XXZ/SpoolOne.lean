module

public import XXZ.LoftJob

/-!
# The unique joining letter of a list
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



theorem no_join {l : List (Record L)} (h : (l.filter (fun m => !m.2)).length = 0)
    (i : Fin l.length) : l[i.val].2 ≠ false := by
  intro he
  have hv : l[i.val] ∈ l.filter (fun m => !m.2) :=
    List.mem_filter.mpr ⟨List.getElem_mem _,by simp [he]⟩
  rw [List.length_eq_zero_iff.mp h] at hv
  exact List.not_mem_nil hv

theorem solo {l : List (Record L)} (h : (l.filter (fun m => !m.2)).length = 1) :
    ∃! i : Fin l.length, l[i.val].2 = false := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    cases he : m.2 with
    | false =>
      simp only [List.filter_cons,he,Bool.not_false,ite_true,List.length_cons,Nat.succ.injEq] at h
      refine ⟨0,by simpa using he,?_⟩
      intro i hi
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (no_join h j (by simpa using hi)).elim
    | true =>
      simp [he] at h
      obtain ⟨i,hi,hu⟩ := ih h
      refine ⟨i.succ,by simpa using hi,?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => simp [he] at hj
      | succ k => exact congrArg Fin.succ (hu k (by simpa using hj))

end XY.Square.Spool
