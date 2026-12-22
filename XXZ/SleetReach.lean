module

public import XXZ.SleetRange

/-!
# Uniform comparison within a time-space box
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

def Reach (w : Film L N → ℝ) (Z c : ℝ) (ho : 2 ∣ L+3) (a : ℝ) (D R : ℕ) :=
  ∀ i j k : ℕ, i ≤ D → j ≤ R → k ≤ R → Drift w Z c ho a (offset L N i j k)

theorem reach (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hc : 128*t ≤ C) (hy : 0 < y) (he : 3*y*R ≤ 1/8) (ho : 2 ∣ L+3)
    {D : ℕ} (hd : dt N*β*D ≤ 2*R) (hs : Once t K β ho N R (3*y) C) :
    Reach (Frost.law t K β N) (Crown.moment t K 0 β L) (price β L C (3*y*R)) ho
      (β*volume L * y) D R := by
  have hw (v : Film L N) : 0 ≤ Frost.law t K β N v := cycle_nn ht hk (dtpos hb N).le v
  have hx (b : Bool) (k : ℕ) (hk : k ≤ R) :
      Drift (Frost.law t K β N) (Crown.moment t K 0 β L) (price β L C (3*y*R)) ho
        (β*volume L * (3*y)) (k • east L N b) := by
    intro d
    refine trail hw (fun e => ?_) d
    simpa only [mul_assoc] using hs k hk b e
  intro i j k hi hj hk'
  apply Drift.rate hw
  all_goals rw [show 3*(β*volume L*y) = β*volume L*(3*y) by ring]
  · have := dtpos hb N
    apply past_trail ht hk hb hc (by positivity) he ho
    exact le_trans (by gcongr) hd
  · exact hx false j hj
  exact hx true k hk'

end XY.Square.Sleet
