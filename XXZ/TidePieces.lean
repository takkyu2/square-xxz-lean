module

public import XXZ.TideDistinct

/-!
# Summing lower bounds over successive short runs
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

variable {l i b m : ℕ} {F : Mark L N → ℝ}

theorem value_nn (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) (l : ℕ)
    (hf : ∀ x, 0 ≤ F x) : 0 ≤ value ho u z l F :=
  by rw [value_sum]; exact sum_nonneg fun _ _ => hf _

theorem value_mono (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N)
    (hf : ∀ x, 0 ≤ F x) (hi : i ≤ l) : value ho u z i F ≤ value ho u z l F :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => hf _)

theorem value_diff (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N)
    (F : Mark L N → ℝ) (hi : i ≤ l) :
    value ho u z l F - value ho u z i F = value ho u (visit ho u z i) (l-i) F := by
  rw [sub_eq_iff_eq_add']
  have he := Tide.join (Coil.forward ho u) F z i (l-i)
  rw [Nat.add_sub_of_le hi] at he
  exact he

theorem pieces (h : Run n (b*R) ho u z l) {f : ℕ → ℕ}
    (hh : ∀ j ≤ b, Run n (j*R) ho u z (f j))
    (hf : ∀ x, 0 ≤ F x) (a : ℕ → ℝ)
    (ha : ∀ j < b, ∀ i, f j + i ≤ l → Run n R ho u (visit ho u z (f j)) i →
      a j ≤ value ho u (visit ho u z (f j)) i F) :
    ∑ j ∈ range b, a j ≤ value ho u z l F := by
  let W (j : ℕ) := value ho u z (f j) F
  have hk (j : ℕ) (hj : j ∈ range b) : a j ≤ W (j+1)-W j := by
    have ht := mem_range.mp hj
    have hx := hh j ht.le
    have hy := hh (j+1) ht
    rw [Nat.add_mul,one_mul] at hy
    obtain ⟨i,hi,ht'⟩ := hx.later hy
    unfold W
    rw [value_diff ho u z F (hx.ends hy (by omega))]
    have ha' := hx.ends hy (by omega)
    have hz := (hh (j+1) ht).ends h (Nat.mul_le_mul_right R ht)
    exact (ha j ht i (by omega) ht').trans (value_mono ho u _ hf hi)
  refine (sum_le_sum hk).trans ?_
  rw [sum_range_sub W]
  exact (sub_le_self _ (value_nn _ _ _ _ hf)).trans (value_mono _ _ _ hf ((hh b le_rfl).ends h le_rfl))

end XY.Square.Tide
