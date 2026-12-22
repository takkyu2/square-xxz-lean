module

public import XXZ.RackJoin

/-!
# Identical endpoint color relations for the two histories
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Batch
variable (pack : Batch B h M u A w P F) (hf : Fill u (A.biUnion F) v)
variable {r l : ℕ}
include pack

include hf

theorem balance (hj : j ∈ A) (σ τ : Config (Site L)) :
    chain (fun _ => True) (part (Loft.area p j B) u (Reel.clock h j w)) (2*(G*D)) σ τ ↔
    chain (fun _ => True) (part (Loft.area p j B) v (Reel.clock h j w)) (2*(G*D)) σ τ := by
  rw [run_iff,run_iff,pack.read_old hj,pack.read_new hf hj]
  have hh := (pack.pass j hj).word.fits (fun _ _ => True) σ τ
  simp only [and_true] at hh
  refine Iff.trans ?_ hh.symm
  simp [Helm.drive]

end Batch

end XY.Square.Spool
