module

public import XXZ.ShoreCharge

/-!
# Only internal bad cells pay for the jump count
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

def faults (p : Layout L N) (A H : p.Blocks → Prop) :=
  univ.filter fun i => A i ∧ H i

theorem interface {A H : p.Blocks → Prop}
    (hh : ∀ i, ¬H i → ∀ j, f i = f (i+arrow p j)) :
    Reef.area p A f ≤ 3 * (faults p A H).card := by
  have hd (d : Dir) : ∑ i, Reef.gradient p A f d i ≤ (faults p A H).card := by
    have hv : (faults p A H).card = Brook.tally (fun i => A i ∧ H i) := by
      unfold Brook.tally faults
      congr 1
      ext i
      simp
    rw [hv,Brook.tally_eq]
    refine sum_le_sum fun i _ => ?_
    simp only [Reef.gradient,Reef.edge,Reef.diff]
    split
    · rename_i hc
      rw [ite_eq_left (show A i ∧ H i from ⟨hc.1,byContradiction fun hu =>
        hc.2.2 (hh i hu d)⟩)]
    exact Nat.zero_le _
  refine le_trans (sum_le_sum (s:=univ) (fun d _ => hd d)) ?_
  simp [Ice.Dir]

end XY.Square.Shore
