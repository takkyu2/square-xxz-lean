module

public import XXZ.CanalPort

/-!
# Entries of the operator that forgets specified bits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def Match (S : Finset X) (α β : Config X) := ∀ x, x ∉ S → α x = β x

omit [Fintype X] in
theorem change_eq {S : Finset X} {α β : Config X} (h : Match S α β) :
    changeBits (S.filter (fun i => α i ≠ β i)) α = β := by
  funext i
  by_cases hi : i ∈ S
  · cases ha : α i <;> cases hb : β i <;> simp [changeBits,hi,ha,hb]
  simp [changeBits,hi,h i hi]

omit [Fintype X] in
theorem unique_change {S A : Finset X} {α β : Config X} (ha : A ⊆ S)
    (he : changeBits A α = β) : A = S.filter (fun i => α i ≠ β i) := by
  ext i
  subst β
  by_cases hi : i ∈ A
  · simp [changeBits,hi,ha hi]
  simp [changeBits,hi]

theorem free_entry (S : Finset X) (α β : Config X) :
    free S α β = if Match S α β then 1 else 0 := by
  rw [free,Matrix.sum_apply]
  by_cases h : Match S α β
  · rw [sum_eq_single_of_mem (S.filter (fun i => α i ≠ β i))
      (mem_powerset.mpr (filter_subset ..))]
    · simp [h,kick,change_eq h]
    intro A hA hn
    have hx : changeBits A α ≠ β := fun he => hn (unique_change (mem_powerset.mp hA) he)
    simp [kick,hx]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro A hA
  have hx : changeBits A α ≠ β := by
    rintro rfl
    exact h fun x hx => by simp [changeBits,show x ∉ A from fun h => hx ((mem_powerset.mp hA) h)]
  simp [kick,hx]

end XY.Square.Canal
