module

public import XXZ.FlakeFit

/-!
# A finite simultaneous estimate at every scale for sufficiently fine meshes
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

variable {k l : ℕ} {b m : ℝ}

def Ladder (t K β C γ ε H : ℝ) (ho : 2 ∣ L+3) (N R l : ℕ) [NeZero N] :=
  ∀ k, k ≤ l → Level t K β C γ ε H ho N (side R k) (tol ε l k)

theorem Chain.ladder (p : Chain γ ε b R)
    (q : Phase t K β C γ ε (rate b (side R l))) (ho : 2 ∣ L+3) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Ladder t K β C γ ε (rate b (side R l)) ho N R l := by
  filter_upwards [eventually_all.mpr (fun k : Fin (l+1) =>
    q.start (p.stage (Nat.le_of_lt_succ k.isLt)) ho)] with N h
  intro _ k hk
  exact h ⟨k,Nat.lt_succ_of_le hk⟩

def floorSq (ho : 2 ∣ L+3) (R n k : ℕ) : Film L N → ℝ :=
  slideSq ho (n*side R k) (side R k)

variable [NeZero n]

theorem Ladder.step (p : Ladder t K β C γ ε H ho N R l)
    (hf : Room L N n (side R l)) (h : Tempo β N n) (hk : k < l) :
    Warn (N:=N) t K β H (tol ε l k) (floorSq ho R n k) (floorSq ho R n (k+1)) := by
  obtain ⟨q,hq⟩ := (hf.refine (side_dvd hk.le R)).layout
  rw [floorSq,floorSq,side_succ]
  exact (p k hk.le).grow h hq.place

theorem Ladder.bottom (p : Ladder t K β C γ ε H ho N R l)
    (hf : Room L N n (side R l)) (h : Tempo β N n) :
    Warn (N:=N) t K β H (tol ε l 0) (meanSq ho R) (floorSq ho R n 0) := by
  have he := (hf.refine (side_dvd (Nat.zero_le l) R))
  have hp := p 0 (Nat.zero_le _)
  rw [show side R 0 = R+3 by simp [side]] at he hp
  obtain ⟨q,hq⟩ := he.layout
  rw [floorSq,show side R 0 = R+3 by simp [side]]
  exact hp.first h hq.place

end XY.Square.Sleet
