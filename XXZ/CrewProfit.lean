module

public import XXZ.CrewIncrease

/-!
# The product lower bound for simultaneous insertions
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

theorem profit (M : Board L N) (hf : fresh u J) (hh : apart J)
    (hs : ∀ a ∈ J, a.2.card = D) (hc : 2*(work u + J.card) ≤ D) :
    (∏ a ∈ J, gain M D a) * M.weight u ≤ event M.weight (Fill u J) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [prod_empty,one_mul]
    have hv (v : Story L N) (_ : v ∈ univ) :
        0 ≤ if Fill u ∅ v then M.weight v else 0 := by split <;> simp [M.hw]
    exact (ite_eq_left (Fill.zero u)).ge.trans (single_le_sum hv (mem_univ u))
  | @insert a J ha ih =>
    have ht := ih (fun b hb => hf _ (mem_insert_of_mem hb)) (fun b hb c hc =>
      hh _ (mem_insert_of_mem hb) _ (mem_insert_of_mem hc))
      (fun b hb => hs _ (mem_insert_of_mem hb)) (by rw [card_insert_of_notMem ha] at hc; omega)
    rw [prod_insert ha,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht (gain_nn ..)).trans (increase M ha hf hh ?_)
    intro v hv
    have hg := idle_count a v
    rw [hs _ (mem_insert_self ..)] at hg
    have he := hv.load
    rw [card_insert_of_notMem ha] at hc
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show D ≤ (idle v a).card * 2 by omega)

end XY.Square.Crew
