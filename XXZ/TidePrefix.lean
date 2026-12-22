module

public import XXZ.DockReady

/-!
# Additive costs along a finite permutation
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

def amount (σ : Equiv.Perm X) (f : X → ℝ) (x : X) (n : ℕ) :=
  ∑ i ∈ range n, f ((σ^i) x)

variable {σ : Equiv.Perm X} {x : X}

omit [Fintype X] in
theorem zero (σ : Equiv.Perm X) (f : X → ℝ) (x : X) : amount σ f x 0 = 0 := by
  simp [amount]

omit [Fintype X] in
theorem next (σ : Equiv.Perm X) (f : X → ℝ) (x : X) (n : ℕ) :
    amount σ f x (n+1) = f x + amount σ f (σ x) n := by
  simp only [amount,sum_range_succ',pow_succ,pow_zero,Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply,add_comm]

omit [Fintype X] in
theorem join (σ : Equiv.Perm X) (f : X → ℝ) (x : X) (n k : ℕ) :
    amount σ f x (n+k) = amount σ f x n + amount σ f ((σ^n) x) k := by
  rw [amount,sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [add_comm n,pow_add,Equiv.Perm.mul_apply]

omit [Fintype X] in
theorem once (σ : Equiv.Perm X) (f : X → ℝ) (x : X) : amount σ f x 1 = f x := by
  rw [next,zero,add_zero]

def Safe (σ : Equiv.Perm X) (f : X → ℝ) (x : X) :=
  ∃ n, 0 < n ∧ amount σ f x n ≤ 0

end XY.Square.Tide
