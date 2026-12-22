module

public import XXZ.DikeFraction

/-!
# Lower bounding the mean size of a randomly hit subset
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

theorem count_mean (A : Finset X) (D : I → Finset X)
    (h : ∀ x ∈ A, a ≤ odds (fun i => x ∈ D i)) :
    (A.card:ℝ)*a ≤ uniform (fun i => ((D i).card:ℝ)) := by
  let f (i : I) (x : X) := if x ∈ D i then (1:ℝ) else 0
  have hb (i : I) : ∑ x ∈ A, f i x ≤ (D i).card := by
    calc
      _ ≤ ∑ x, f i x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => by unfold f; split <;> simp)
      _ = _ := by simp [f]
  refine le_trans ?_ (uniform_le hb)
  have he : uniform (fun i => ∑ x ∈ A, f i x) = ∑ x ∈ A, odds (fun i => x ∈ D i) := by
    rw [uniform,sum_comm,Finset.sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [odds,uniform]
    apply congrArg (· / (Fintype.card I:ℝ))
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ D i <;> simp [f,hx]
  rw [he]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

end XY.Square.Dike
