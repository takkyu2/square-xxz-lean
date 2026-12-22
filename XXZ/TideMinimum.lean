module

public import XXZ.TidePrefix

/-!
# A local prefix inequality suffices on every finite orbit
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

variable {σ : Equiv.Perm X} {x : X}

theorem uniform (h : ∀ x, Safe σ f x) :
    ∃ N : ℕ, ∀ x, ∃ n ≤ N, 0 < n ∧ amount σ f x n ≤ 0 := by
  choose n hn hh using h
  exact ⟨univ.sup n,fun x => ⟨n x,le_sup (mem_univ x),hn x,hh x⟩⟩

theorem balance (h : ∀ x, Safe σ f x) : ∑ x, f x ≤ 0 := by
  obtain ⟨N,hN⟩ := uniform h
  have hv : (range (N+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  choose n hn hh using (fun x => exists_min_image (range (N+1)) (amount σ f x) hv)
  let g := fun x => amount σ f x (n x)
  have he (x : X) : f x + g (σ x) ≤ g x := by
    obtain ⟨k,hk,hp,hv⟩ : ∃ k ≤ N, 0 < k ∧ amount σ f x k ≤ g x := by
      by_cases hx : n x = 0
      · unfold g; rw [hx,zero]; exact hN x
      exact ⟨n x,Nat.le_of_lt_succ (mem_range.mp (hn x)),Nat.pos_of_ne_zero hx,le_rfl⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [next] at hv
      exact (add_le_add le_rfl (hh (σ x) k (mem_range.mpr (by omega)))).trans hv
  have hs := sum_le_sum (s:=univ) (fun x _ => he x)
  rw [sum_add_distrib,Equiv.sum_comp σ g] at hs
  linarith

end XY.Square.Tide
