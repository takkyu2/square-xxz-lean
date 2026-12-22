module

public import XXZ.CrewLoad

/-!
# Summing the insertion inequality over all permitted positions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

omit [NeZero N] in
theorem cuts (W : Story L N → ℝ) (E : Story L N → Prop) (a : Ticket L N) (m : Letter L) :
    ∑ i ∈ a.2, event W (Harbor.cut E i m) =
      ∑ v, if E v then ((a.2.filter (fun i => v i=m)).card:ℝ)*W v else 0 := by
  unfold event Harbor.cut
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases he : E v
  · simp only [he,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul]
  simp [he]

omit [NeZero N] in
theorem places (W : Story L N → ℝ) (hw : ∀ v, 0 ≤ W v)
    (h : ∀ v, E v → s ≤ (idle v a).card) :
    s * event W E ≤ ∑ i ∈ a.2, event W (Harbor.cut E i none) := by
  rw [cuts,event,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases he : E v
  · rw [ite_eq_left he,ite_eq_left he]
    exact mul_le_mul_of_nonneg_right (h v he) (hw v)
  simp [he]

omit [NeZero N] in
theorem full (W : Story L N → ℝ) (ha : a ∈ J) :
    ∑ i ∈ a.2, event W (Harbor.cut (Fill u J) i (some a.1)) = event W (Fill u J) := by
  rw [cuts,event]
  refine sum_congr rfl fun v _ => ?_
  by_cases he : Fill u J v
  · obtain ⟨i,hi,hh⟩ := he.once a ha
    have ht : a.2.filter (fun i => v i=some a.1) = {i} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr hi,fun j hj => hh _ (mem_filter.mp hj)⟩
    simp [he,ht]
  simp [he]

end XY.Square.Crew
