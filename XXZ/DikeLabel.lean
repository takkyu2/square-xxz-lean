module

public import XXZ.DikeCorner

/-!
# A constant vertex value at both inactive boundaries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (p : Layout L N) (S : Finset p.Blocks) {i j : p.Blocks}

theorem low : label p S i = some false ↔ i ∈ S := by
  by_cases h : i ∈ S <;> by_cases ht : thick p S i <;> simp [label,h,ht]

theorem high : label p S i = some true ↔ ¬thick p S i := by
  by_cases h : i ∈ S
  · have ht : thick p S i := ⟨i,h,by simp [Region.Close,Region.near]⟩
    simp [label,h,ht]
  simp [label,h]

theorem anchor (h : Corner p i j) {b : Bool} (he : label p S i = some b) :
    vertex p S j = if b then 1 else 0 := by
  cases b
  · exact ite_eq_left ⟨i,(low p S).mp he,h⟩
  exact ite_eq_right (by
    rintro ⟨k,hk,hc⟩
    exact (high p S).mp he ⟨k,hk,adjacent h hc⟩)

theorem bounded (i j : p.Blocks) : |vertex p S i - vertex p S j| ≤ 1 := by
  unfold vertex
  split <;> split <;> norm_num

theorem common (hi : ¬thick p S i) (hj : ¬thick p S j) :
    ∃ b, label p S i = some b ∧ label p S j = some b :=
  ⟨true,(high p S).mpr hi,(high p S).mpr hj⟩

end XY.Square.Dike
