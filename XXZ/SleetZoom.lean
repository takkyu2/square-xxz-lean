module

public import XXZ.SleetAvg

/-!
# Two comparisons for squares of real means
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

theorem div_mean (f : I → ℝ) (a : ℝ) :
    uniform f / a = uniform (fun i => f i / a) := by
  simp only [uniform,← Finset.sum_div,div_right_comm _ (Fintype.card I:ℝ) a]

theorem dist_target [Nonempty J] {f : I → ℝ} {g : J → I → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ j i, |g j i| ≤ 1) :
    |uniform (fun i => f i ^ 2) - uniform (fun j => uniform (fun i => g j i ^ 2))| / 2 ≤
      uniform (fun j => uniform (fun i => |f i-g j i|)) := by
  have hd := uniform_abs (fun j => uniform (fun i => f i^2) - uniform (fun i => g j i^2))
  rw [uniform_sub,uniform_const] at hd
  refine (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [div_mean]
  exact uniform_le fun j => dist_mean hf (hg j)

theorem dist_source [Nonempty J] {f : I → ℝ} {g : J → I → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ j i, |g j i| ≤ 1) :
    |uniform (fun i => f i ^ 2) - uniform (fun i => uniform (fun j => g j i) ^ 2)| / 2 ≤
      uniform (fun j => uniform (fun i => |f i-g j i|)) := by
  refine (dist_mean hf (fun i => norm_one fun j => hg j i)).trans ?_
  rw [uniform_outer]
  refine uniform_le fun i => ?_
  simpa only [uniform_sub,uniform_const] using uniform_abs (fun j => f i - g j i)

end XY.Square.Sleet
