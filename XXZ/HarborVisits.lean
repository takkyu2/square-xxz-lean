module

public import XXZ.HarborSpaced

/-!
# A product lower bound for a single inspection cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {P : ListOf L N}

theorem visits (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (ha : 0 < a) (hg : ∀ d ∈ P, enough t K δ a v d)
    (hh : spaced P) (h : allow v E P) :
    gain a ^ P.card * event (Crown.weight t K δ) E ≤
      event (Crown.weight t K δ) (fun u => E u ∧ good P u) := by
  induction P using Finset.induction_on with
  | empty => simp [good]
  | @insert d S hd' ih =>
    have he := active_bound ht hk hd hs (hg _ (mem_insert_self ..)) (restrict h hh hd')
    have hv := ih (fun j hj => hg _ (mem_insert_of_mem hj))
      (fun j hj k hk => hh _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk))
      (fun j hj => h _ (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hd',pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left hv (gain_pos ha).le).trans (he.trans ?_)
    apply event_mono (fun u => (Crown.weight_pos ht hk hd u).le)
    rintro u ⟨⟨hu,hq⟩,hu'⟩
    exact ⟨hu,fun w hw => (mem_insert.mp hw).elim (fun eq => eq.symm ▸ hu') (hq _)⟩

end XY.Square.Harbor
