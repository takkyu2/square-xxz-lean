module

public import XXZ.FlakeLadder

/-!
# Concentration of the square averaged over a fixed tiling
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

variable {γ ε H : ℝ} {n : ℕ}

variable {l : ℕ} {m : ℝ}

def Detected (t K β ε H : ℝ) (ho : 2 ∣ L+3) (N R : ℕ) [NeZero N] (m : ℝ) :=
  Alarm (Frost.law t K β N) (Crown.moment t K 0 β L) (β*volume L*H) 2 (4*ε)
    (fun _ => m^2) (meanSq ho R)

theorem Ladder.finish [NeZero n] (p : Ladder t K β C γ ε H ho N R l)
    (h : Tempo β N n) {q : Layout L N} (hq : Fits q n (side R l))
    (hd : Detected t K β ε H ho N R m) :
    Alarm (Frost.law t K β N) (Crown.moment t K 0 β L) (β*volume L*H)
      (2+1+l+1) (28*ε) (fun _ => m^2) (pinSq ho (n*side R l) (side R l) (pin q)) := by
  have hw := (p l le_rfl).phase
  have hw' : ∀ v : Film L N, 0 ≤ Frost.law t K β N v := hw.weights
  have hs := Alarm.next hd hw' (p.bottom hq.room h)
  have hh := Alarm.chain hw' (floorSq ho R n) (fun k => 2*tol ε l k) hs
    (fun k hk => p.step hq.room h hk)
  have he := (p l le_rfl).fixed h hq.place
  exact (hh.next hw' (Alarm.flip he)).tighten hw' (Crown.moment_pos ..).le
    (by positivity) (tol_sum hw.cost.eps l) le_rfl

end XY.Square.Sleet
