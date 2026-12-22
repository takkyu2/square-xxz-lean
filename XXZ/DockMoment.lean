module

public import XXZ.PortWorks

/-!
# A localized exponential moment for jointly rare marked cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dock

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {E : I → X → Prop}

omit [Fintype I] in
theorem moment (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (he : Rare w Z s E)
    (S : Finset I) (a : ℝ) :
    Sleet.Cost w Z (Real.exp (a-s)*S.card)
      (fun x => a*(S.filter (fun i => E i x)).card) := by
  let f (x : X) := w x * Real.exp (a*(S.filter (fun i => E i x)).card)
  have hf (x) : 0 ≤ f x := mul_nonneg (hw x) (Real.exp_pos _).le
  let P (T : Finset I) (x : X) := S.filter (fun i => E i x) = T
  have h (x : X) (_ : True) : ∃ T ∈ S.powerset, P T x :=
    ⟨_,mem_powerset.mpr (filter_subset _ S),rfl⟩
  have hu := Port.cover_sum hf S.powerset P h
  rw [show event f (fun _ => True) = ∑ x, f x by simp [event]] at hu
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Bay.selections S (Real.exp_pos (a-s)).le) hz))
  rw [Finset.mul_sum]
  refine sum_le_sum fun T _ => ?_
  have hh : event f (P T) ≤ event w (fun x => ∀ i ∈ T, E i x)*Real.exp (a*T.card) := by
    rw [event,event,Finset.sum_mul]
    refine sum_le_sum fun x _ => ?_
    split
    · rename_i hx
      have ht : ∀ i ∈ T, E i x := by
        rw [← show _ = T from hx]
        exact fun i hi => (mem_filter.mp hi).2
      rw [ite_eq_left ht]
      unfold f
      rw [show _ = T from hx]
    split <;> simp [mul_nonneg (hw x) (Real.exp_pos _).le]
  refine hh.trans ((mul_le_mul_of_nonneg_right (he T) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add,← Real.exp_nat_mul]
  congr 2
  ring

end XY.Square.Dock
