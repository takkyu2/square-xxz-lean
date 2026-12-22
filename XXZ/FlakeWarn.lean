module

public import XXZ.FlakePhase

/-!
# Common deviation bounds for the first, intermediate and last comparisons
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

variable {o : I → Mark L N} [NeZero n]

theorem Phase.weights (p : Phase t K β C γ ε H) (v : Film L N) :
    0 ≤ Frost.law t K β N v := cycle_nn p.pos p.band (dtpos p.temp N).le v

theorem Level.factor (p : Level t K β C γ ε H ho N R u) :
    0 ≤ β*volume L*slope γ u R :=
  mul_nonneg (mul_nonneg p.phase.temp.le (volume_pos L).le)
    (p.phase.cost.low p.size.pos p.size.side).le

def Warn (t K β H u : ℝ) (f g : Film L N → ℝ) :=
  Alarm (Frost.law t K β N) (Crown.moment t K 0 β L) (β*volume L*H) 1 (2*u) f g

theorem Level.fixed [NeZero R] (p : Level t K β C γ ε H ho N R u)
    (h : Tempo β N n) (ht : Tiling (n*R) R o) :
    Warn (N:=N) t K β H u (pinSq ho (n*R) R o) (slideSq ho (n*R) R) :=
  p.size.gain p.phase.cost p.phase.temp p.phase.bound (h.count ht)
    p.phase.weights (Crown.moment_pos ..).le
    (pin_cost p.phase.weights (Crown.moment_pos ..).le p.factor ht (p.reach_all h))

theorem Level.grow [NeZero R] (p : Level t K β C γ ε H ho N R u)
    (h : Tempo β N n) (ht : Tiling (n*R) R o) :
    Warn (N:=N) t K β H u (slideSq ho (n*R) R) (slideSq ho (n*(2*R)) (2*R)) := by
  rw [mul_left_comm n 2]
  exact p.size.gain p.phase.cost p.phase.temp p.phase.bound (h.count ht)
    p.phase.weights (Crown.moment_pos ..).le
    (double_cost p.phase.weights (Crown.moment_pos ..).le p.factor ht (p.reach_all h))

theorem Level.first (p : Level t K β C γ ε H ho N (R+3) u)
    (h : Tempo β N n) (ht : Tiling (n*(R+3)) (R+3) o) :
    Warn (N:=N) t K β H u (meanSq ho R) (slideSq ho (n*(R+3)) (R+3)) :=
  p.size.gain p.phase.cost p.phase.temp p.phase.bound (h.count ht)
    p.phase.weights (Crown.moment_pos ..).le
    (smear_cost p.phase.pos p.phase.band p.phase.temp p.phase.tm
      (p.phase.cost.low p.size.pos p.size.side)
      (p.phase.cost.range p.size.pos p.size.high p.size.side) (h.duration _) ht)

end XY.Square.Sleet
