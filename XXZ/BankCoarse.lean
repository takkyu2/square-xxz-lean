module

public import XXZ.BankFine

/-!
# Coarse field on a neighborhood of the internal boundary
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

variable {D : ℝ} {A : q.Blocks → Prop} {f : p.Blocks → Bool} {g : q.Blocks → Bool}
  {s : Tower k p q} {S : Finset q.Blocks}

theorem coarse_cost (h : Scene p q ho n B k d β)
    (hD : 0 ≤ D) (hS : (S.card:ℝ)*B^2 ≤ 1000000000*D) (g : q.Blocks → Bool) :
    Meets L N d β (fee L B D) (fun u => (1/(B:ℝ))/2 *
      Brook.full ho u (dt N*β) (mask (p:=q) S g ∘ loc q)) := by
  have hv : (Brook.tally (fun i => i ∈ S):ℝ) ≤ S.card := by
    simp [Brook.tally]
  have hz (i) (hi : i ∉ S) : mask (p:=q) S g i = 0 := ite_eq_right hi
  have hj (j : Dir) : (Brook.tally (Brook.jump q (mask (p:=q) S g) j):ℝ) ≤ 2*S.card := by
    exact_mod_cast Dike.jump_out q S hz j
  have hs : 0 < (B:ℝ) := by exact_mod_cast h.pos
  refine Sleet.Cost.raise (scaled h.sound h.coarse h.ht h.hb h.hd.le
    (by rw [sq]; exact h.even.mul_right _) (by positivity) hv hj (fun i => ?_) hz)
    (Crown.moment_pos ..).le (coarse_fee (by positivity) hD hs h.shell hS)
  rw [mask]
  split
  · exact (val_bounded _).trans (by norm_num)
  norm_num

end XY.Square.Bank
