module

public import XXZ.FerryAll

/-!
# Volume cost of all starting points in a set of cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem red_cost (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n) (hb : 0 < β)
    (S : Finset p.Blocks) :
    ∑ z, (if red p S z then 2*(Disk.dt N*β) else 0) ≤ 4*(B:ℝ)^3*S.card := by
  have he := Brook.duration (fun i => i ∈ S) hp ht hb
  have hs : Brook.tally (fun i => i ∈ S) = S.card := by simp [Brook.tally]
  rw [hs] at he
  have hu : ∑ z, (if red p S z then 2*(Disk.dt N*β) else 0) =
      (Brook.tally ((fun i => i ∈ S) ∘ loc p):ℝ)*(2*(Disk.dt N*β)) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    congr 2
  rw [hu]
  linear_combination 2*he

end XY.Square.Ferry
