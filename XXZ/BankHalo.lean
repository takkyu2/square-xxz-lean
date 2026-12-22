module

public import XXZ.BankLong

/-!
# Padded sets of coarse boundary cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bank

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def halo (p : Layout L N) (S : Finset p.Blocks) : ℕ → Finset p.Blocks
  | 0 => S
  | j+1 => Dike.around p (halo p S j)

theorem halo_size (p : Layout L N) (S : Finset p.Blocks) (j : ℕ) :
    (halo p S j).card ≤ 27^j*S.card := by
  induction j with
  | zero => simp [halo]
  | succ j ih =>
    rw [halo,pow_succ',mul_assoc]
    exact (Dike.around_size ..).trans (Nat.mul_le_mul_left _ ih)

theorem halo_le {S : Finset p.Blocks} {x y : p.Blocks} (hx : x ∈ halo p S j)
    (h : Region.Close p x y) : y ∈ halo p S (j+1) :=
  (Dike.around_mem p _).mpr ⟨x,hx,h.swap⟩

theorem halo_foot {S : Finset p.Blocks} {x : p.Blocks} (hx : x ∈ S) (j : ℕ) :
    x ∈ halo p S j := by
  induction j with
  | zero => exact hx
  | succ _ ih => exact halo_le ih (Dawn.self ..)

theorem halo_single {x y : p.Blocks} {S : Finset p.Blocks}
    (hy : y ∈ halo p {x} j) (hx : x ∈ S) : y ∈ halo p S j := by
  induction j generalizing y with
  | zero => exact (mem_singleton.mp hy).symm ▸ hx
  | succ j ih =>
    obtain ⟨i,hi,he⟩ := (Dike.around_mem p _).mp hy
    exact halo_le (ih hi) he.swap

end XY.Square.Bank
