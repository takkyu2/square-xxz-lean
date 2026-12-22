module

public import XXZ.TideFare

/-!
# Payment by the net signed duration on any good prefix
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

variable {F K : Mark L N → ℝ} {l : ℕ}

def debt (ho : 2 ∣ L+3) (δ : ℝ) (F K : Mark L N → ℝ) (z : Mark L N) :=
  dur ho z δ * F z - K z

theorem paid (hh : ∀ i < l, F (visit ho u z i) = F z)
    (ht : value ho u z l (fun y => dur ho y δ) * F z ≤ value ho u z l K) :
    value ho u z l (debt ho δ F K) ≤ 0 := by
  simp only [value_sum,debt,sum_sub_distrib,sub_nonpos]
  rw [value_sum,Finset.sum_mul,value_sum] at ht
  exact le_trans (le_of_eq (sum_congr rfl fun i hi => by rw [hh i (mem_range.mp hi)])) ht

theorem now (ho : 2 ∣ L+3) (hd : 0 ≤ δ) (hk : 0 ≤ K z)
    (hf : |F z| ≤ 2) (h : F z = 0 ∨ 2*δ ≤ K z) :
    Tide.Safe (Coil.forward ho u) (debt ho δ F K) z := by
  refine ⟨1,by decide,?_⟩
  rw [Tide.once,debt,sub_nonpos]
  rcases h with h|h
  · rwa [h,mul_zero]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,dur_abs ho z hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right hf hd).trans h

end XY.Square.Ferry
