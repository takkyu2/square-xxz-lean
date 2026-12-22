module

public import XXZ.FlakeTempo

/-!
# Admissible fields at a single spatial scale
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

structure Phase (t K β C γ ε H : ℝ) : Prop where
  pos : 0 < t
  band : 2*t < K
  temp : 0 < β
  cost : Factor C γ ε
  bound : 1 ≤ β*H
  sp : 4/K ≤ C
  tm : 128*t ≤ C

structure Level (t K β C γ ε H : ℝ) (ho : 2 ∣ L+3) (N R : ℕ) [NeZero N] (u : ℝ) : Prop where
  phase : Phase t K β C γ ε H
  size : Scale γ ε H R u
  step : Once t K β ho N R (3*slope γ u R) C

theorem Phase.start (p : Phase t K β C γ ε H) (h : Scale γ ε H R u) (ho : 2 ∣ L+3) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Level t K β C γ ε H ho N R u := by
  have hs := p.cost.low h.pos h.side
  have hr : 0 < R := by exact_mod_cast lt_of_lt_of_le zero_lt_one h.side
  filter_upwards [once p.pos p.band p.temp (show 0 < 3*slope γ u R by positivity) hr p.sp ho]
    with N hn
  intro _
  exact ⟨p,h,hn⟩

theorem Level.reach_all (p : Level t K β C γ ε H ho N R u) (h : Tempo β N n) :
    Reach (Frost.law t K β N) (Crown.moment t K 0 β L)
      (price β L C (3*slope γ u R*R)) ho (β*volume L*slope γ u R) (n*R) R :=
  reach p.phase.pos p.phase.band p.phase.temp p.phase.tm
    (p.phase.cost.low p.size.pos p.size.side)
    (p.phase.cost.range p.size.pos p.size.high p.size.side) ho (h.duration R) p.step

end XY.Square.Sleet
