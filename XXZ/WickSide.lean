module

public import XXZ.WickLine

/-!
# Every original mark has a fixed boundary representative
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

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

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
variable {φ ψ : Film L N} {i₀ : ℕ}
include pack

theorem side (hj : j ∈ A) (hr : r < 2*(G*D)) (hx : x ∈ Loft.area p j B) :
    ∃ l, (l=0 ∨ l=2*(G*D)) ∧ ∀ φ, Crown.Valid (Region.turns u) φ →
      φ (Reel.clock h j w r) x = φ (Reel.clock h j w l) x := by
  obtain ⟨t,ht,he⟩ := pack.first hj
  rcases le_or_gt r t with hh|hh
  · refine ⟨0,.inl rfl,fun φ hv =>
      (pack.straight hj (Nat.zero_le _) hr.le ?_ hv hx).symm⟩
    intro a _ ha he'
    have := clock_inj (pack.room hj) (show t < 2*(G*D) by omega) (ha.trans hr) (he.symm.trans he')
    omega
  refine ⟨_,.inr rfl,fun φ hv => pack.straight hj hr.le le_rfl ?_ hv hx⟩
  intro a ha ha' he'
  have := clock_inj (pack.room hj) (show t < 2*(G*D) by omega) ha' (he.symm.trans he')
  omega

theorem line (hj : j ∈ A) (hx : x ∈ Loft.area p j B) :
    loopAt u (Reel.clock h j w 0,x) = loopAt u ((pack.pass j hj).job.tick,x) := by
  obtain ⟨t,ht,he⟩ := pack.first hj
  rw [he]
  refine (nodes _).mpr fun φ hφ => pack.straight hj (Nat.zero_le t) (by omega) ?_ hφ hx
  intro a _ ha he'
  have := clock_inj (pack.room hj) (show t < 2*(G*D) by omega) (show a < 2*(G*D) by omega) (he.symm.trans he')
  omega

end Batch

end XY.Square.Spool
