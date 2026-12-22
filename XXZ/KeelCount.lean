module

public import XXZ.KeelLocal

/-!
# Counting only descendants of the prescribed outer footprint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

theorem rates {C : ℝ} (hC : 27 ≤ C) (hk : k ≤ 4*M.k) (x : ℝ)
    (t : Tower k p M.r)
    (hh : Priced M.weight M.norm (27*tiny M.k) (x*(M.d*(B:ℝ)^3)) P)
    (A : Finset M.r.Blocks) :
    Sleet.Cost M.weight M.norm (C*A.card) (fun u =>
      x*M.d*((B:ℝ)^3*((univ.filter fun i => P i u).filter (fun i => t.up i ∈ A)).card)) := by
  have he : 27*tiny M.k*(Bay.domain t A).card ≤ C*A.card := by
    rw [Bay.domain_size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc, mul_assoc 27]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht : tiny M.k*8^k ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hk)
        (Real.exp_pos _).le).trans (Quay.cover M.k)
    linarith
  refine ((hh _).raise M.hz he).le M.hw fun u => ?_
  have h : ((univ.filter fun i => P i u).filter fun i => t.up i ∈ A) =
      (Bay.domain t A).filter fun i => P i u := by
    ext i
    simp only [mem_filter,mem_univ,true_and,Bay.domain,Shore.inside,and_comm]
  rw [h,Quay.count]
  exact le_of_eq (by ring)

end XY.Square.Keel
