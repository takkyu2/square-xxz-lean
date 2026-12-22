module

public import XXZ.TidePieces

/-!
# Counting exceptional subpassages without multiplicity losses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {b : ℕ}

omit [Fintype X] in
theorem loss (x : ℕ → X) (hi : Function.Injective (fun i : Fin b => x i.val))
    (S : Finset X) {a : ℝ} (ha : 0 ≤ a) :
    ((b:ℝ)-S.card)*a ≤ ∑ j ∈ range b, if x j ∈ S then 0 else a := by
  let A := (range b).filter fun i => x i ∈ S
  have hh : A.card ≤ S.card := by
    apply card_le_card_of_injOn x
    · exact fun i h => (mem_filter.mp h).2
    intro i hi' j hj' he
    exact congrArg Fin.val (@hi ⟨i,mem_range.mp (mem_filter.mp hi').1⟩
      ⟨j,mem_range.mp (mem_filter.mp hj').1⟩ he)
  have he : ∑ j ∈ range b, (if x j ∈ S then 0 else a) =
      ∑ j ∈ range b, (a - if x j ∈ S then a else 0) :=
    sum_congr rfl (fun j _ => by split <;> simp)
  rw [he,sum_sub_distrib,← sum_filter,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,sub_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) ha) _

end XY.Square.Tide
