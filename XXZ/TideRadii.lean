module

public import XXZ.TideDuration

/-!
# Disjoint smaller passages between successive radii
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

variable {l i b : ℕ}

theorem Run.ends (h : Run n B ho u z l) (h' : Run n R ho u z i)
    (hh : B ≤ R) : l ≤ i := by
  by_contra! he
  exact h.prior i he (h'.flee.mono hh)

theorem Run.sub (h : Run n B ho u z l) (hh : R ≤ B) :
    ∃ i, Run n R ho u z i := by
  obtain ⟨i,_,hi⟩ := first (h.flee.mono hh)
  exact ⟨i,hi⟩

theorem Run.times (h : Run n (b*R) ho u z l) :
    ∃ f : ℕ → ℕ, ∀ j ≤ b, Run n (j*R) ho u z (f j) := by
  choose f hf using (fun j : Fin (b+1) => h.sub
    (Nat.mul_le_mul_right R (Nat.le_of_lt_succ j.isLt)))
  refine ⟨fun j => if hj : j ≤ b then f ⟨j,by omega⟩ else 0,?_⟩
  intro j hj
  simp only [dite_eq_left hj]
  exact hf ⟨j,Nat.lt_succ_of_le hj⟩

theorem Run.later (h : Run n B ho u z l) (h' : Run n (B+R) ho u z i) :
    ∃ j ≤ i-l, Run n R ho u (visit ho u z l) j := by
  have hh := reaches_between (h.stay le_rfl) h'.flee
  rw [← drift_sub ho u z l i (h.ends h' (by omega))] at hh
  exact first hh

end XY.Square.Tide
