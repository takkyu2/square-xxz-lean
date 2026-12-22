module

public import XXZ.CrewBundle

/-!
# The total weight of the family of possible outputs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

variable [NeZero B] [NeZero G] {F : p.Blocks → Finset (Ticket L N)}

omit [NeZero N] [NeZero G] in
theorem Bundle.size_le (h : Bundle u A G D F) :
    (A.biUnion F).card ≤ G*A.card := by
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact card_biUnion_le.trans (sum_le_sum h.size)

theorem payment (k : Bench M B G D) (hp : Sleet.Fits p M.n B)
    (h : Bundle u A G D F) (hl : A.Nonempty → light M.mesh (Moor.room B G) u) :
    M.weight u * (per B G*M.d)^A.card ≤ event M.weight (Fill u (A.biUnion F)) := by
  by_cases hA : A.Nonempty
  · have ht : ∀ a ∈ A.biUnion F, a.2.card=D := by
      intro a ha
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      exact h.ticks _ hi _ ha
    have he := profit M h.fresh h.apart ht (capacity k hp (hl hA) h.size_le)
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (M.hw u)) he
    rw [prod_biUnion h.separate,← prod_const]
    have hh := M.scene.hd
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (per_pos ..).le hh.le)
      (fun i hi => one_price k (h.size _ hi) (h.one _ hi))
  rw [not_nonempty_iff_eq_empty.mp hA,card_empty,pow_zero,mul_one,show (∅:Finset p.Blocks).biUnion F = ∅ by simp]
  have hv (v : Story L N) (_ : v ∈ univ) :
      0 ≤ if Fill u ∅ v then M.weight v else 0 := by split <;> simp [M.hw]
  exact (ite_eq_left (Fill.zero u)).ge.trans (single_le_sum hv (mem_univ u))

end XY.Square.Crew
